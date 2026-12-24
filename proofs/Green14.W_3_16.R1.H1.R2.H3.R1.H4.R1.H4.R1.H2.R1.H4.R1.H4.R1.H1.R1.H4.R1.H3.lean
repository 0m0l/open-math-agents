import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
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
        exfalso; apply hn; left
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
        exfalso; apply hn; left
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
      exfalso; apply hn; left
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 238 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 238, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 238 →
    (Bit (Nat.sub (Nat.shiftLeft h 238) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 238) 1 = low 238 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 238 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 238 ≤ tiles n 1 * 2 ^ 238 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 238) h =
        Nat.sub (Nat.shiftLeft h1 238) h1 + Nat.sub (Nat.shiftLeft h2 238) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 238 = Nat.shiftLeft h1 238 + Nat.shiftLeft h2 238 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
            ← shl_eq h1 238, ← shl_eq h2 238]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 238) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 238) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
-- A 7-bit index handles the 124 most frequent splits.
-- Indices 124 through 127 carry another five bits.
def choices : Nat := 0xedece7e5e3dcb4acaaa8a688868482807f7e7c7b7a787672716f6e6661503b37130d0b090705030100ebe9dd11020f1508061b04e6231de1d92719170cd1dbdf0a1fea2de22fc3d3d70e33decdd52914e42531352b211c10cf1a16e812c1bd18c9d8c7391e9ce03f26c55322cb28b52e98d645bfdaa04b323dcad22a2043d024992c36bba23aa546adb941304cce9ec84994c66d3cae7338b7d45fc26a3eb267406c47cc34b160b39769be5a589f56914d4ac4629a51af964ebc44aba1598785b652b87764c05dba65a38a4f5548797d9b5cb05ba4428357688f90749d6b758e935ea795a98b8c92548d81638970

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 124 i then Nat.add i (Nat.shiftLeft (Nat.land (Nat.shiftRight a 8) 31) 2) else i
  Nat.land (Nat.shiftRight choices (Nat.shiftLeft j 3)) 255

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 124 (indexOf a) then 13 else 8)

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
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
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
      let p := splitCell code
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
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 238) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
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
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx512 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_480 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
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
    (hk : reject3 e 238 g 4 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000400010000008404001000000000000000000000001, 0x150000000055d5048000000000000000000000000000) :=
(br 156
(k 5 12 0x1ed6c1485402395b34af844d300845cc5f138468c76bf)
(br 162
(k 9 21 0x67e8ad1a3933cde27e4523e0115ec24f002529951abc726bbf6e384566ff6199c72578bec150ffa113859d146437a1c2a8d052ab92066209c22150300dec3e3985a90aa2913d4a352a1bf55aa507e911153c9c2a1951634550f86c4ea4df07a1b1557f2620dbac9e322ba9770910a8fc96624f270363ff1493c66540d6ce30263db703fb6695b10c43177214736e2551b6e0fd9b16e9559cd9ad0b520fb1245552924563f5881b492a691bf40307d1f2392b4d81fa90082401d4824030e3232abc729e1a036dc350bed366127854aa19a901f60febb86a553906a61c71f8326503ed3c4cd24a2795452b102b6f6d8558e1bd14f7d43fd86a55c713294e4270a4326a551b0b135293292cfc6506232390d995bd8e4b4f03f11a4b611234dfa017313c7a9917f267e88aeb3e9e84c9e3b8f496f608aec8645e11cebc0c159548a060b92cbf94cbd8f46c27f1894e402fe248c2b60d0c352063b8080cd98fad43d0107cdf348098d58b7352dd84fe64995ec0b9e0986a02afef01fda5149955e72115de7b648c83401349cd955e3792516453d1ca7af8d24d9cc4f903ecd206129a57c22569a4275b00802695f03ecc427a353)
(k 8 17 0xf40c379e82c7c78818065f5a9e91f34217de203670547e66022bd5291033447efca1788046c431aa556e1b990671903138cec42993889aa952d86209170d81f6528722e1f07f4501748e4ad61030480ab312966251b8132bcee91ffafe0fbb100c22bf00fa4f30cfda9b03009886dbc6a54a076208a6a061980806017bef0cc7a9e897a457a2a6c0c6c9e141ac430ffcc21995916d8dd6caf0fd6c02fa3b8dc0269b105c1b818ef278187c16b601275f06d6200c3eee379303e036ba1110063734806c41f6e6198dc37931c6b327818221202ebd2666721ef8c720fb0f6a103295a2b7ad0450596819b8ac664e5ba3044be1941fd4d8f81f62bb70d)))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000400010000008404000000000000000000000000001, 0x150011000055d5048011000000000000000000000000) :=
(br 162
(k 9 23 0x2c9021b0a87e1585f10519499ffd219249bc1521275f2147e214d642bbd9a6cfe195f0426b4e8157d9c1a9fc325e5f0641b64824fa632f2fb782e17c67240ca24d44e53220322ebe636d0a25eca108dabe2f09c7af187084be0986cbede36f46b0c964511483135828fe325e5fbd02a02978c9ad9d6c17944527b2f8c99417c8a0a3fc48cb386966cf0be590544948be8d65690103e86610a2629b59429fc360c92c0a154377be27f2f99112d6ef31cbb36abddfef0a9d2591219e8d130a9d25957c53605ff70991576172a93855ac12dbd8e4e73854f0f62132abc96448ab595a0fcb1615844b6286125abdbc210ab17c5b70a1de2ce4856cc9d0a9e32279465194864ca4eaf7f0302b7a2480994ac98dfc3e4e220337a259939e1829329b615621905e090cd28344b321b6943229012642936850ac9ae9664514c89614bc9b149b4aa06284bc67c4e454e283f03375864f91c8bc9fa6c8b2c2192d95e0514984337a16c02008d41a1f19d9618323f09f9194f064b6017fbd6fd80dd097ab26ae300aeb594db8c9efe1640d84e330a84fe596b146b2e347e99f141b27804612a8b26a519153c0c5e9a49fb860d804d6591fb393e416546066b27cb0c4fa978ee98802a5994c405610361f6e804c415115de9d5781b0b580a0d4b24b030d8a4f601317f19c1513ddd2b8abd19271247e6112465864f11bb26c9389ec2396b0729f8ada1a8147a190abce15068de6518a34e75bbd12dcf52098a41b56223bb3c1af10907e0961178f829351b0c2353f80a1fdbd39992b)
(br 108
(k 9 17 0x4a973faf83713b9c242f0f05ebe05848be1f2336f117c2d09158165f62887ac049acda722113788a2b1078be4e2fe1b1457ce2e30864cf6d26d670f90af0c272c4dc1e1b4447257d21797c6bce3e78a6c2b2fca81fd0499fe2950e4aa1f25cd8cc3967959e2212fb2db83fd629ff946b68865ca4d8e4211c8dfa1619244aa09b73715f386986058cc322e04b74d627e83fa6d086166d68afce5cab1ad024049fd7c849c5f2c85c126d5fac405432424b2f08a88124f3658944b658902725bf3f18501a22088c8b20d1fc49c4866289cc60f789a86e5e0d50a1524888f52cc408121a5591996caa5e1547d27e4da5ebf186c52f7707eda393f8266db7bd78ac958491f8969f96fac8643f852a5fc9c6ccf04ec27d5daf8c209c452c86139a81137138c8f83e0f58abf371282c9cb4362b73)
(br 174
(k 9 21 0x2cc52b2c3448940cac8bf6852581925ac8c71536253700d864da510fd6a6c1a8a78c0c2c4ab20329d035931f105e09a24fe4b0c9dc0c61ecab58ad11f1afc46b05bc78d64ac18af8b26e39384a2314dc28062f8845c920f57c920f1b9a8fc4a3b6d0811378dd8255f0a807e22883f5714030760626f104de28151f50a2df5fcfc90bcd23f1e83cda05e151e83cbf6629b851299808853c49fa9b5997c368a46a31030b5903d018bb684a66021b41ba292cee14f8acabc0c66566d944449c2cf246616695824e1613f41640827036d17d288d1ea2e148b277199808bb3354a94290298902d48ce149d364a1896625850f13d122513a2c1e850c43e666e1ac6d270782d2a37592be900f8505808e43681bec0c37e23774ac85b478cf1748e4024a549a401c2b6b04028661596cc0b2b006298505c96291b42a034ac111792c1369b93f98148842f8c7206a2f33ac858e7046614abcbe053c6a2d9c107ccc259fdd2065f0e9032fb5e08cc949c13818449613af9b4dc251ce183d8bcd496053fac8f4d657460b2a336f18bf616851ac961918a1715362506c5181832b73774b042c9c0f4c476da18917246d37eadc2fd8034b8be4c22142859b86e6df309c1922a6c4e8bc919239a51bb69aea4190640a0c81694c44a27c10da271dc4a2785a96fb2808dac91383e05358ca0f0b0c8c10b3689f3c60fc6e490327591c95f383a40ff03a9270fe4e006c2da696b5999c05860dc5c2a8534a89d29b338ce850c9843ee9373483c2c9b2b73)
(br 150
(k 9 20 0xfecea24ce35028dc1e334d80907a799c7e1f8f5840a549ab983100a523b07a55351f8bd2ba536be3c48b3a890359116370483c0304cfa355f2491694c4e613c0ab27322c8a73710be5ace048f48a7197b31903fa010dfedd308041fd09cdcd2e60f87103270d822449a8bcfc9513a4ac83653c0149a531192b09256c5599470c771b92856008646f956d99c8364245d127d1f8dc663b010d41913a257c2f9a83522b7b1dc53c7e060ac0cbc1e148fc1e10842523707f3ba4763c5b6eb2079c5cbc131f8886eeb088ac0c9bb043f0ddd6e34ae9078ac4c2a9a9c5147113fdb637d8e20917f103592bc371980b8db203717d08fed443fae6278e401191e2e95939978d858211f8182113112059b62af80e5c0182ebf1a14884063d1303ccc00e956e1e336f1be383d1daf80decc52780319028084ea56b25618730cb3ddf2c50d83d9c172f89cc7198ec041e110044e1139ba4a2934d9b212061b0b02f38b0eed273612ec9160b86c065f93285807e2730a2dfa41bf387b2c88457d9bf3a8ba43616058b4361f248fcac3897d0a16b339a3)
(k 9 18 0x22039d1a968a4967f0c95af13c46eeb1497c229527e94401ceaec53d2d62fa95b222bdc4b1a88814031485d7dac49a893c0a117fa32ac24866ac31b7b1d3c0c5f018845c6b519fc03ad0859fbc1909fe4524abc32db031b8502e36e95087d7f42b9d42e90373092335f01976290a40c5a2799c257e2f80c350294d2ac87a0332842052919c284ab31900c675e80e1f225024066514c280645adafc4a128bf770a33ce17cb2035f90a5945a57f1fd823f8bf74a5b0a4c6036b73010052e02404153a184fe5a060a43fb315b82fb18818113100662ca07fe0615b7e9593a4bf5905a06152fc44168d9e30a98819a8171c25c0d3c0af61af8cbeff460a432420246a7f28a8c617b6f2271c310c8086aafdb030fd467f1115e0601198dc28c221086fc5218452b285108b83e8511164352f965b73a1f908186d818a566dc0323fc0196abc521b8ae38f7037ba3e7184fe57866b46e6700b42638dccf0aa3e72855e519fca4ced6e6162281f922d08047e00bf8c957ad80452162740349229fc8b38824ff925a78a584b03650c88a3f04407ce054f7a4a5640b13a0604d7804ca1f9fca496d6e60289602c0cd40ab27fa32b)))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000400100000008405000000000000000000000000001, 0x150010100055d5048001000000000000000000000000) :=
(br 100
(k 5 9 0x398e68fb211681ed33989c8220c9cb4453e07)
(br 164
(k 5 11 0x106309ec3efe159c8140d93fca25b6dac7a4e613832bfef8ad061a73110341c079f)
(br 150
(k 7 13 0x1a150969d0ff6ac7ad5b9cdc9c5588975ce4b155a46e55cfbc9060d78b4cd29f3141b52372b0459e2a97557a6089747d04d5cfab84288824d2957901f9069bfde2694faa4ac1e360fc3f158873ee75968a14424b5d07e22ba46ff02cf87fceb210da22a722511b1)
(k 9 23 0x33d0a1e1503655579f4350a223d05c3512c864fcbd8aa2e258c46ae3119bae87e1fbd8c22a12778d4960d486f60a05e4dbe2210a746a3f0fc7fa152746a0d2e86a151fea3ec25ac12c6aba0c42fd591688b086a4bf71742ef3a44922d110debb560afe029743f2bd746bd21e1092c2ca5ae88a4b2483f2221e824425b0a07f1febbe25847135bdd2ce70f12e160c9c7481574051ca28f3b0aca145d0da15fe4c28c2a25d30612c2a9f94f80df3a0c3f2d0f93994443de42c939ce1a2cca8b2d23a4a107f74e541e9f2cc34d306561a88469aca58acab159fc3db7b6d1f60a2c9a68fb8322614548372eaddfc7fceb2e9428880fc1f9739fc86b2851650b069f96093a7c4b0fd22152242fe8290d077a953a4dd646b59b450a72221f623189f6ab0dc2e7f3dae84b41a25fde622258d47c3fbcc44f65a07cf78e9f04b3581512b21f27208887ab99e4686a7d621b6d945a63df109cd90ac960292cfeb20bf4aa5a4e1383594270ac727e2d2588c2a6adb112904be9b1624aac2051752ce93f958970603f297d30958d422be5de976dc190a8a0ab6da286308148685bb7b0ac2b0ae0c271fedd3e6ff0caffcab202896864518cadec341c2b0c40eaf428853f8440e1274cb81edfc43ceb20a4b04d0a6b260a8855c9d3f7e0225d7f12dacf22b1f0ac6a4b0a904421e1bc3e17088ad44356f9b868868313ec36cf214834312c7eef6b0d8896837510773))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000400100000008404000000000000000000000000001, 0x150010100055d5049001000000000000000000000000) :=
(br 174
(k 9 24 0x27eda4aea93244b73579387a0ba59675e259d5ec2aa6d56465121378046f5a84e4db1c867562ac98404cb956140544b586a59309588a6f836d1296a6135854e61679ce656254b164e61f1888a156daf0f1b5a4448145668d1f480515f49d556de029d5477a41acc6285009d5b53e66ba08e253a751f92c2e7f12d5e750f07e7fbb31ebcea4b2bc3c11614547e4310b266adaf64687f6258da736b06a256d578989e754292d0c3c1f3f9d2756d33831ac214ea1f9341a6c54124f51b69c86b1cacdb44ea6221124b0fc963e1e224964e75250d6856d45a447e7f519c84ea62221290bf267f845563d37c2f91ea59945210a245214aee14297525e48eb5e1093c9675195921fdaa4a2f6648a5fc02de13fc353a8547611c921556f651a6c026eda216ed5e3f8969f32abd645f2369650aea0bb0a17c8c2eada7885f2ca732767c0413baa249625aee14ab061b66de21aceada650112d0e95359b60ce674cfb793a3555abcaa6d0d507c6167a4e61feae7f1c6d579cd3ede561e154da2b1b5073e1ed20a9ede2370dc572a691a44b464286a08cfb6abc3ce40c0ac38dc3d9653c7e15e9399fc636d9fce60a39d64e69622abdd4028ac43b1808ffa4cc7515a9885011f806f604b0bd2662b033837b691d54cb2da0e1db26574f00a8b071a97407f575462e8bfc5d45c3f52cca0194b581ab5dd81cbafe2581cca290546e7b038518e4f597502fd6392d2e3527b5acc0e7512a9a0c222bd3)
(br 162
(k 8 17 0x21a241c0a4a390438bb25064a0e3941008c456518340ab09060e4a4e93a0514b5a8c51deacc1a253905c6ed200e34ba6f831dcd3b32a1a48366567a8ad5db4ed5088a25aacb6baa2259a8073dc0e966536a79125d10d2d84152192e740105152de5d356b18cba032ed464b930087b4bc492c0b66174eff21913766d07108f606d70a09b44e393d66cd8aea14984c70283975fc9c414999437a346f2ada221a4c4af09a7441009d41c1f3a904455c2a81805467315f2e31289b1f2a81c4b424b4302a4b4b81844d45498a8cac0f9a81c020f81d162101c068fb0907c4411a37f06a0611750d4424f012a9398acda06076b832753)
(br 150
(k 9 19 0x13a8901235278515cc285754f87e2cdce4eb225c0a57098509dad74411046b3e028b4b2208bfe594aaba6de45b96ec75716cfb59589749ac822213dd36ea558ed3e9b4b00caecc750ea7e8a823aba416baa249682f26b09d364da288a2d4bbcc2c185a16a08d5ba0993f60d7899655098554441374f84fbc83414960e07fa7b3505496c20509607492d1101fe88bc87b588221788040284d571a3e855940309815bddc168858a4179009b8f605018843d9bf456828840f08b14d607a97727e9518addf07e5e20780ddc02a78b40707a48bfc433f0a0dca34a8df9c859f79147260fc8c20fd8440a9d51cda0ba82a2ac26a37706af62ff11224ea0e225044252104443c1e5467545419b8325324459b0b83c1da0ecc6e13c5af2831886a051696506410fe95195a4da46481374a7c3de4c4820d8faaf452a8a86a61169582ab313c1992158d5921ba306d533e74a7c541ed631dac2e451690c9d09b24012373a824341cf815e4229690d36ea0e2a9446a0f26a1b6b208ae8c1b15c4e9eb3274b5d4454c112d4af91537addda6906885a3068e2112528c1a7b68906ea38878257513d65a20db30e376938517fcd85a9700d7108824020fedb351959c82fec96141a30a145a06a8cacab0da260c1b530361aa3391113c02850937b0d42a8e0c016f1666f0d51854e5743113c311387ec1ceaaac5c2a08e4892db138940e038b85592a214ecd5d7f6a37533)
(k 9 23 0x9b590687f610897563731cbb01c45ec1e21051124f08aca18961156d1c284fd2ca148aea08884454e80c42e6435196536fe7486a0b854ba9b593f89836dc0a93f41e278b221f712c6aad17ec98597b014422b66019dc2202bf89f36ad0870fecdd7a7708c9a6cafe74604928e48564c15133b90e24119d01c1430819740e050b5e6b23dc29b95657f9740e8732af45d776fd481ac4a764c038b53c6a9d59b70074f21bd884b33610b77269ba3e900a963d038b4052581c278d68c0f242e1ad64281152ec50711b590e14c229891aa747942b15d487051743c42936ebd209ffd29b0b834feba660213b66ee166feee1aa30086a4f015641fe8240a87e735adc3cac6b234cb2d378844b915deaf1eaed590c3427c98ae8d0a2ea15d49339d56430e209571a9fc37d9dc5b26d6e64492e17e8d5ee962916c28874b5bbc9d43e0c0ad92351be086a0d72494bf2af0304dd6af1e84424030f00c1c0f8541e063d4e8840ec20b5dee70fbfa6c1fe83fd1441e26388a5140c2227b28173d076b73136062587c15279fc5747d9cc3606d7461f592a9031e83c0e159fc0ee654b96ce0c13e592512deea6d4603cc24507e4b43e2257838ccb779894669bb37553))))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000400000000008404001000000000000000000000001, 0x150001100055d5048000000000000000000000000000) :=
(br 146
(k 8 16 0x93008646b284030fff50dafcfe175e20607114f60108e851f21761d563678df989d41f16956360546c5a49156911b168dd3c3f42038dea51b174923e0387cdf6fd230862194302af40443aad16022d1b9ad7ccc00a4dcbcee9002e943b70a117ee1e4cf6430ce7b8750b97a5ac944aa2924be2046c46491561f508d88cc4bee72aedc3541d2d4892073f97c27fa44be1cd581edcd257c9cccc118b48a5da9284cc8239370e5caa113f8cc80dc39bc7aba0f40cba0c8d8012f9ecf6ac7b3ac8a065f00a7928229ec024a693d0d8a93495c97d47a86c0c029e39f11a586393707c929111d3)
(br 156
(k 6 12 0x260504d7f2230b577a205d6dcc71005065a7b22ba8385a1f50866ea22a30313a886b62b229e8f86c0225d31cc5a339c48ad3751a6eaf6a35f)
(br 106
(k 5 7 0x149743e2a8a48c5f9bb8c36a61eeb4a601b585f616d3)
(br 98
(k 7 13 0x1f93117fc8378a6e84971dfe1113f59c2fb04629019b05801437093c6b424a218a1117896804f63daac262d0a47a028a0c4053c0141a48027b0f8a8265fd58dd7ccc45308d50a1166c5f67bd3)
(br 162
(k 7 17 0x31cb51eaf87aba18f28de429e84c0c05449748112c1357b9d8e2bde0a86319ed4f3d6c4353082b624f42f88267d7303174130323254c857819544612d5e1925318a8a7841298cbf9468c46ab3031e97532f6011b03637110a9747c1856c3d370304844022a57c220dcd55e631e34a9b319e84c0c47e99c6c3d013153)
(k 9 19 0x4486c318186d4c4b889d2291e96c7ccd327781c360bf436fe5a3381f90feebc8a07e886bf03f4435db448a6b677712cc332330c7ea3d119ea5d1740a5367813d4061ebd54c035e8f4b5029ad9c1fd77f1053e281951e2151481fd443359ecce2d3d00fea0a6629f49e2872ac5ab3774a80e6636021746c3e6882617f8afcc0c53244b634031687d3253e902d369902d4c362bef7c4381815337a0f95f6030ab032edfa04291eeff9ad8169929974b7d3524b9ac0a03a9af5332a749f47af112a5a7b073317a063d2e80607efc5163cf6536e3a50c707ef99ad26b6ee0a406ce5d5eca87a5a8d6bf911839980803674c8cee33d9ae4c56229a623fbbce24bbd9b6f13c526e9e1099280e9702fd936b21c26bf04c0a9a0298418e6c1c7a9bb2499299808d64300612d58a40ed64b8645287c21ac86b6937b098d8430714974f6139900e15149746c35e39fdde3159809180a177220a0ee73c47f2497c5c2a8392b382a919b2020e66990b577cb6432ce3100a6527de0cd9c22014c85b6c86644fe01971b2d850443d2e8f82ad4b38320e5a0e2ce6b5b528181f90b5da055dd661fd07e4dfa3acf4b347ca98230f9ebd407e23b94dd605f88ce0b3311f20a022180fd0b338ce35014c8d816931aa643d578219ad6d9c0d4c870184c0a1f1531c2a03490044335819f83f33114d31a12fc52134d72a01fe4f218086c4681c5226af032505a65bc3088caaaf10cb40c12077d0361f01dfbb54a2b08cdc44991190aef3593d6c020b5f73))))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000400000000008404010000000000000000000000001, 0x150001100055d5048001000000000000000000000000) :=
(br 162
(k 8 17 0x13c826b03310ce2b039540da44a21984fa2a9acc64139818c239398d57c566e99088155b148439d5783fd528c4366a830b63f31718953c6ca9463360ffa67c50da18cf42729cc553f9cd6d4a3fdef03044fe3a83fc1a98d28f8621b3fa0c6b06d6d92a53af78fe3e423a984043505406213f899028850cfece6273518481fecfecea3a51849e21008956c508840267ef750ea47e988eab63ebe3f8029e610d60746730fe450c9840c0227fad95821b1088d6061a88cc2be18c6a7a27ec8a1dd8c7a4535031b4c64b3f91516426200db44699108225f0188dfcdf207ce913e4352fc85ce6060188b5d18431f75155464f073727)
(br 158
(k 7 13 0x3f926805ce2b7885ff0aa5ff674d9de77cc9a8c144cfc69307bccc85a3c80f09930ff274606161666fd0fe5e4fe0188cce1b00a6c00f2ffc981bc858ce0f994d0fef9cdb01fa0f0b1f8d43603c6a196100ace5a0b4d066e90ba300c110b7f3127)
(br 156
(k 7 14 0x170a92a2ae54443c76b66d1b426b11e81da40284c364e2f16c3c951554444cc255349cae2b9340f5b199a404172d9341307d2a0133049a5b545cc312083fd5228788a5eb33482673558e6d225008cc731993a88251ed58556dd40ca3466412f9b47895cc56c3c7a079f17fe730f884732a8cda47a5ba3104560f39)
(br 160
(k 8 18 0x1540e62018b446820990c154097ba806090242ede1b9f0569b0b00e152a8c6251303790544a6919a682a84eb5534a25348bdd546549a40aab51cfa8897639d4ce15a5d8e6707e93467add3b4a4d388fc1cc404a3345ca322b359c86f1499404a1790cadb31870bba5308641602129dd6d344d18cc41607852934065536620b14b525107db84ba94a7505d184a009e52a633b93a2d218261c0088c244a0b4a05c2fd6b05d1839382b01058e4548d446a27d0d8e5b4188083d899e2728cc89625018244f03815562886b6701004a26b4cbcb4426947986295a509753d)
(br 164
(k 8 16 0x1194a0b1f0f44a364e8149e3f1fcc2f210c02f22b1b22c36131b9bc5c00a6a94551296918383f12b180416558154208f5506af79a55f0acaad11087c27c8ac6c724580b684201005a219cd643272b88b272b9888a69324cac48b2711294e274a79ad7c08a2c9d62160107c6d41a64bc6de43c7d00f07d22b1c8231486c230d889687c424f462f9367c831c82a5f1f1086c020f90c2fec5c25c90a898daa50c48c16088f884dc188382c2b464e1fa2c2774888e43dd454844567283c512b8aecd323e2890804011b6d73)
(br 176
(k 8 22 0xb116ade64066b1c8049b0e64f79518b504ea1ba0bec2e84326f9128160ffd0b09a163806cf4a3e97dd422a2c5fb319f010c473030f1c89f312b4cb6891030bf235e89e80f425739c230b98db649717a9ceee45379821ff8983bb19840c462155588067719c1710f5b5ac40bf59be4f5441f01cfa6325818420197fac46aa3f5b0843ea14c878956a989e48a3548af3c625132796b18add28778c82c0e7131395cd4a039444ac96b0064bea848fc4a422c47ae6db408922a3e399b6732523e918c55170587a42388f8be071507ba8421286b557f2544a864f1acf23135058bf20605abe6f03108b83505f58bf23e0b58d02150382dc71aa5c2a7923e9a327)
(br 144
(br 182
(k 8 15 0x2549910804a12a82c1e634ae520452db1021b036d8441e00c1c1f969a05f90307a68148197c7b2a776b731313f6af3195e4a259fc4a220d80dbe1e15873657f27e88d61b3190223311dd5fa226a9444030f87a2e5c318183c11818f4c6254d1f4d6e62639846d69745afd5846150c64a2922c4a5a0e0f0881e8b1f051ffe27ecfa0f008640c03149f92c4a1292c110794976831492cbf30215156134192c0c1707231923d290a8962503db432548610cbece259775)
(k 9 19 0x1dd0e2a71826454580ba5d48b25b9803f1a34f4befe578ee062ff026d399d5140694170f8d67f778b4160677806eee63f8653693cc4e61903010220466d4adf4a98bca0c790be903695c0d1602620b750f0513b844f4be0f7f1026374818be070dfa37f9afac0521acd1694c400a4c6ad6b301c2221e90452fe43fd315980a0d334a0be6202990f790a2e60f18a97443988c248a9708a0251254f3661a80f15c421bbfc15e525f7bab38d654b254615e90350bf2e65fd86416e77fe30850ece15510c6b1e9df4a86b6d25abc3615058443bb5b98673103e261b05bc9cc77e5e90f1fcce1554d28bfc01b9ba552a5077eb549141f4a047d645a507bc9cc04ac038028635a938442010d6a7a54a304054a4f109fecc7f3c83bcf32752ee0f1321b98557f3c85d026d1cad7d2a5a33bce29726ecd46ea4a1485fe17e4327765aa453c60d57d16071f92c15f52628368d2a8c5fe2a244369882c6b0103548481562b7c16061d4320602a90d9a80b0c988649bed3601e952bc8c6e67e1e3b992b7269dde657a0e940f08b982a9752a31712a0600442123f0066b5e0aa0535108b5ad77d645a50c81efba183dcab3228521501c974a0fef75689cd9c048fc1ed66d12a0f04406ef4a62048d4a54b00815e44b8b5af441f0d9de8cac108046a609826351a36b09e2a172a44fa551bc9cecc9b6708697a90788626acfbd9c8a797525a1))
(k 7 13 0x453126a7ce25f5b800cd44c1fa4d4dbb87fdba44f94100882dd0f89f2f23902c82793989f2d2563c8e60c7535827afb5808ac73620d90e642697d05cab71083b3284c5ff08abc0c8a1f88a3f0cb352298899dd3e0602dab157))))))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000500000000008404000000000000000000000000001, 0x150001100055d5048011000000000000000000000000) :=
(br 154
(k 6 12 0x750fe516253e8dc0b1d9ad16be0206416d982f0d069ba10095a640b885b49a05db40401006adde4f6b16d3216368047f21e1097c3e950d)
(br 156
(k 7 15 0xe44a01476be7d07808de0f58af49c0142cac4a394cb450650823053c84c361683154360dbba4c4a28852f216831127056d14ca0c44623e87d6cae390087809896849c271109c3dd534718ac2cbff1e96c734615b144217f95c2f019f)
(br 106
(k 7 12 0x222f3c46c42da36c92d10738d06a11f0ffe553a906221f149748c5525a0cda0b210553a233aa142a8564c2c235ecaa6f1b0fc18a47d378fad185029d487a49c0f869b4527b1e8e5425b2b)
(br 174
(k 8 21 0x13bc46b3ca14ab6d078da0f0509d79272503686371d81c6d13af9f82a85448ac4ea15ad7cd93383bf819852f010ba3d27078db273707e4f221790b0e951b80cb6d0a6d2545938bc57e85f2870f1bea81293828de44044f4181e7f17a18ec6c4186eba42464982cda09c14fe83728043c569903b0be57a370110e0c161e514cc2862793f8be947fa41b15804057d08a64515d836ba118887c852101cba1510846210fc3a181f872bf401210505353564e309aa9105258ade249888814e86c04565e1e9a109b4a23d1365e111b802a5789e29a1f0a721df6be1b35442170e60de21e558dc9cc3338e4272508c6d3b558de2c2056a156d311ca0cf27e3e88b3382938380ba88b1d808d6b34a8441636999f)
(br 98
(k 8 16 0x1f1ba94421b61aa43f38a0c5ba975426450e2c345834bf6ba38a94f4c4045f13db6721b0092833ae83f14375745f37ea6dd2b7310d4281b165b9281178a6e842c36c5a149721b892e0c9c0b1c8a443098940a128584a224e3285d02270da451fcba062ce92b89c44961e9a0a5867112a0cfa0293cfa43310949b338290c9d7e02115a24f249384a188086db449228fc03065a004fa37272307)
(br 178
(k 4 8 0x418e5e2bf42856f11be1a7207b7045344f9)
(br 186
(k 8 16 0x2e1f4bc947b0f86c520206d74c41b174043e0b945e4725630879615a8c8ac62050fd568b22c148b1ec48949745a5908135a8cabc564b1b3c45c0ba25028b578c8ac9645804148c3e3f813315269b8589188436581fe4a8b051fd163d9d0104c4ae51692d06af158d916bf1fc947a3f0a9183938426d00956910589e142700b55220849f67f5b0516c76053f804ac81328b92c36c29c862a44cb0a728316cac0540a5404bc3c3f02f9130aff5b748adfd863296d7e6d8b1161540879b52c7d222ac961921833064e6d284ac2b0f8544c6c2dbfa2c49252311)
(br 198
(k 9 18 0x3edb379941bf2c9ccb520ba0f36c1a5a24113fa6674272b05c566d1b4445e6506ccb36ae83c3e13918aea5aeac89096ac062074dd0a7a7402164b3fa0c9c614e81e650c48a892adf088d829f10ab284af120d86672b0ac4b660b4cb6804e424d369f424ea254532397883c5601fa170b013709c17c81c26d63710756374d85e29f109d0a1427418955f20683c65219ad746f33f42e6e1e8be45f17cfc4a26070629e9d0de6d0797c7a6261419e53b564e02139e26dab0989b769581b911e4830d25d59385651578ec268399a101e5fab04f42a6cc41a7e6b6d01a906c6e359fcf1d11b8684ad10082c01856d39a5094a24586c860024f088ca240f9226108045f21ec96349c7621c72214f4c817c939b6253a510d095d50d94405323b8500406db4155d17ca1d0c1b3b0f027988599c230fbc9383c02853701f6d009f9fc5e0f0d6da1b0d2be9)
(br 150
(k 8 21 0x795d0b12bb8ba375299d4479429460de213c62512b41a1410fa45f3323e3c4561f37d28dd260f01c7ef11087c560fec272fd08842557c87e95450a2e13c260372db66e32c4a0da5ab5f0ab97618be0a830150c34d61fba615743f1dc6e1a12ba6141319224323f672170d0603fc6e050a4934b5605b0c7e4b814cec50dc565086e7d37a24c4142d86830fadedb430d359dac374c2aea881a1f9d88985068657c7a3e0eb051faac2d868325cd63b09816957c5c44a740a28f4c283808510113ca20ba506e839959894a20b83cacf1108580434e4bd1e3575203556815d1483c040107aac210a89bb9a4bd1c42a630d391b)
(k 9 21 0xe4810df49e22b0d0bcbe31788728378aad03aa2e97c62071717502290881c8c6b1f0ce16ab038c595440ca64560b5d08b946f0383e1b10996a40883d5e969d1581085fc4debaa356d602e6f51110c73144a78c2960792e16674c8cae8360e860b66405a8816058940e0f6b87a11bc56e50105144fe07084e37fd846211742e2310d4b58583c566e068421fa11ec1caf908855ef9dc7f05a190605c297fc15a5d3c8683a11b1fc0b310a8f82a1f1f91841bc99d32d118ae90ad8ab0b1560b3fc2b44c515accce2905f1ad80daac1e214cc1b45366705868ac638fc2c054302c560e0f31a1a90ab154fafe3d1fa79880a8598a144389bb05414053f868634e9e44a856b0282abf17c8fc1c85358780d28460087d7426290789d2260c56d60f40456321750e0518fea02621606f5d31038599c566e1a0086c92151085b978501434068284c22ca10b6cde2c2100ff19278be44e8ac02620082c2a2316846144c6e7e0889b0108a64372ec9b58640d8362d0888c42f2d66fd25e900d5f85a799cf29930b950a12aa542711c6740dfa9e0b32928c4e3d20d0aa9e0dab6b02ef4bcddad4034555629249f5026b0b168490d1942a2c046b558b95e632e9fd16460a2ea2d6a8526e74286d4f29e3e408b9d20faea2c8cdc013188c528b5f84a8b85135f27))))))))))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000401000000008404000000000000000000000000001, 0x151001100055d5048011000000000000000000000000) :=
(br 154
(k 8 15 0x2d96c99b45e57078841f0bc5f2b8490d040f026cc9d462569c184dbd6fa44b786065065f3f938d2172d878ca5b1697808365132c9c410b46f172707888825b14482dad32f2b02556b151856daf53886c112f8221ea31511205158f81cda016103cb100b884efea32101f109f413525b0f28804bc2c212a4134a56c9c1e1203c9c822b1304e1b36b7c440e863f99c4ba615fe5f1705c0e5f5b5199)
(br 106
(k 7 13 0x148b8397c725982c588246caa5615856822f859cde84f169a6be11b30a4be754b844f62506a59293a895e2a21614844f13b844ff256052074d0b5997c4a0585c0e252ffc42a37e8327)
(br 162
(k 7 14 0x25592550a82e153650c2c914a407157f00e1b2919990460c224eab27b4688c1d561fcb01c04be789662cbbbc4ff21f92c08a5a18d4132a97f2350ab2dfcf50a9ec6a333275bd13d96292490c15190289e1902bf9d4020b6ae01b35f25)
(br 144
(k 8 17 0x480884221b0009f53aaf3d0884ad8942d1081c36038ac06fcff219c0fcf9a1e64020088c2216865a814fa1e004b40085a85322d0508af8021b03eee870d806fc42923092c0a010865a219d016cb0905c5214828085f21e91854360e1183d09648b888c92247c440e0f86cac072c808021b1bc291f0d8885df80be42c320a8709965ca4b4c82e5b0d9e444941b0480b82824440f321645c3614824aa22160b61f92b888840e1197e291f8885a18362157d8f61b088111343ac92de817da6454bc8c41fa3e1b07c3683430f4d1642c91ab82cadc59e42650ac5564a0f064b2bf04c0e4a0fb3012fcbfb73864d917fdcef3a105ce2ae16f103d8e37f854f2804a10fb758964b7662c96c862a855620f090b8375)
(k 9 18 0x2864c419410c4828a02bb482f202df032023c8547e1f415f0f219411100a3e1b1c80abd014323b412f2b03eae028e42fe9f4961f2f2b6fcc87e0900a22352f8f8e457179085872132657c1311830156a17f83946f8a0c2c098fad47e56469f5222b2aca92c17489f4a467f88045302052c959f100d88ee189641f0500ff1713bd02f7c0985fe8d1490c0a3eae229a0083e32dc43e02c33ea44c41f78cc89eb521885961f67b24416484c681b2d436763e9113032629510455aa13085561f084161f5b576faf82296d7f227d8284c7232a5c8613576f86c467c1902ac4588a45baabe04c13aa0280b2e05f72e268d4097989ca3b1ca7c212bc5cc4c30c80c89a065404bc05bb47d221b1c88a083e588842c822b8655e0116826955e8e5045c4d728fb6e5e1056756392188c188d292792c910b828270219f175042ae0c93c3d278647c6f1860f4d1725c6cb4bd4f918190d8367b2dc32b93e46826195ca223b32b2c4563a812c909e09cef35b8b87808192bbb41208cf93e024d2f5643c7693e025abdd643c012bb3830461b06c5a832f0123611907cef5353e04c362090deb7c13570f17c56021617dc402051653e32d903c025601f7a322b4101fec32057532f8904bcbe014f859c807858ac3583bd5481e35162812f0b20509de888b807cbfe237baa2a91a68b22c825a67c78b9c1e835939991044105a0de2ea26bc53ef241bc416a0bc5e4021951256d)))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000410000000008404000000000000000000000000001, 0x151011100055d5048011000000000000000000000000) :=
(br 158
(k 7 14 0x525b2ecb722570089429528fce4018643c09a1c435d518041f0a4a144b6a3150789407018c9d40c8073a12ab0280f0e9b01d37470a161489a7513136b34628815d6795d06cb22d2b85c932dd4839887701227f878069515591f98804ac9c1f4bc0eb2517281f150393826550f99)
(br 108
(k 8 19 0x1b63d1f0bc1e05c0ccba0c1a7a135d272101e4e3b068e5026d03f66f5884cbcfc28b4c460f27b705b6993aeab8ba17021171583d749c4b378146e2b12d1a552f04e415d38878b4340d119cb6e4428a45dda6551544213f3a6db36bd88fb5b1b44682369544a72ba0f1504d2e054344f0625896146a2149cda0552d0a356734a18150d39033be2b3b1222a8d02b1aa1433a67e8d31b697954130f954961e3609443a6131c87ce26d055a66d2a9783c5d1d8d8aa0d237d00ad300ff119fb6c1f028d01454265e5211627557b814848220ae8bc0f105227a29178980ff0980ca19acc262713d2b83c54577b8ec267e12174fa555910d126102945ec1590c32367e5bb4c0530e39bca32204ff8921a0c32054e92c46b212c550e131b2707)
(br 92
(k 7 15 0x8941792e2f512b12803655149e56ba0061506ae942c72546e0d152b27ac89546185c5b605750b08d9f6998dc7da82da4886c6e62818369119d26ea0c8d415af2bdd40c2c3c0974330855c22fb578592a6c0300c4ff82a68b53e90adc7e522d0f85)
(br 104
(k 8 18 0x18a41b313c85804150c814f26b09e3f0989e612c8b69500a6a0c1ad6061e228a41e3dcfcb20601816848d4f2065d52bb945341481806012ebb83c346c85f6a55b835645ffa30b270a414a8dc40c51adc0c0a2e1b1641a374f9e40d178b406463c8bc2a0d2c8b86c2f03f4f2592ac0a1a9f51a96d0629f4f5185751818bc025a050b2122e00c5e0fd38d64c779a941057710935871032c9185509148b8b23611506b23f28b3b483119029a4d683d3)
(br 88
(k 7 12 0x3fa572509b28a174c16ab0a2012de140c4c95b44b2e878ae5b0fec568681a134380edea44b0c8d60b099d40c3c07ba8659c19174aa03ad1475a010b12c06755287c2938025702da693270857510276136f030fb1)
(br 174
(k 8 18 0xa01adc039f10a62650287dd43c276e83d3e75250074a4f837048c9953e3b0eebc0c0a8484c5e36d50f1768b5786c1b9b1485832b5a8e1c160a724c6cb0a8988d3781826460a8dae89e7a3d99d0a52f59e41c9c9564079153df9a949ef46e0a9d56a6500eec0c617cc26a7eecca190dde8dceb261e012077a572dc3c6e05b684a365778a1f3e62ba9825d879b4049ac4e063b1785d2d48c916494ae0a886942feba9384adace021340c9f00c5eb221526155d8667cce021f2a09c0cea9f4a8bc4d43af54a0bf22ae58540c5eda4aa21224e6d00a36f40b3746e27c803939b49f295d932c1f52034a5109e8ddc0a38e6f0960652d6038de650324cce15298519c02597525d3)
(br 116
(k 9 22 0xa6f3ae98c9e409fa6510b644ea04cb261ab24d90cef61d3098184669b2abd74309eb1436431d62d591fa584c0a0e21e87046089facead4dbc807a56f9dd36c1a36b2940d51e085833fe4f4d4a12f4c262d0712c42015d05d0390d2c52b2e59b079e41bdb64fdad60d1946c13a8641e176e3381c4685fe810081857cc86040ada34ca5f903658a4c615f31318eac21052ab5b6f1ac424b55e382e80d9c5ff4a75d305fe13050b35b470a4e3e8a4b61b0aa040a19fe77d95fa0f3cb58154643b4c1e0d82d740e0a83cea529f96d8291b13ed4652bb95c698c613bd8d5d314f4468a923923f0fc2b4a0e0780da635c99ee8d195bf30b2796b4281435259e4b6050840b0a4fd3145f675006d6020b21c17de9a941e01575fd8210fdb247e5b0990e1302a8d8c8d234ba075916e8dd3a515324260b5187e0e520f17f992f50b994078dc3aad4aa303c0603aac2e05195bdf274d18ad6195ad0a4e058170a6e0589c27f93f25ba35953c4d46138dcf20b0990a0b1906c6e960551838a56b1087952c28f217525eda04db5a8cea527dd34386b42b78b9384e871528c113365ba9d351b5946878581059a63a93546c1c934c322e150fc4251855c94f170d45f927c08cf67c98dbdb44c12dac42c4a8c9601834de9e9f9d32a40b8b53db44c6585c1a4e291c4f62a0a08cca4e810b9361c1c0680be9a78d5ac0d0b4281565addad0b4a034654a40a5d589e8505ba93ae9a6a3558de21812f51)
(k 8 17 0xaa81956e87e91792b8751fb28cac7268364c5a2927036b79350d6aba35018b43f138386217d80ac7629395f217ec80e2f2d5902a0a356b294b2f20ba626b1493ed561b0f34b38062f5d8a53a10aec06b60a9648b550a40a04aca16a4b7771c4cadb194c7d985274b2711be1481db37021312542e9a85190d50b3a26060359c2a4481842461b5d6d084293ab1dbc3788d3c23c71709e61716503c637526c910d812cb4ff33ac2898bd2bf4120d4dacd188702a2cea28bb8a83c151710a32750302bea1b37956036d0780621651186ae89e596c82ace098d98e1509f62d488484c5c48d18133a130aabc0c1484a1c15230a45c0d1b0640c3f13a907270b))))))))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000100400000000008404000000000000000000000000001, 0x151111100055d5048011000000000000000000000000) :=
(br 158
(k 7 15 0x156433e8c67d5daf8125f17cc47c1e844e7aa510bea24689b6d5752460705f5962a148c949917ec991698a14ba3ba6432055dd32192e988f81ce71742a212adcebe75399f6a44a24ccf8e970a926792103c291858deeb2e9f4c914627f98b14b40eee0601a64b6952b27)
(br 104
(k 6 15 0x9848b4458345bda3150a09ac2c8bec1fd508a1311be40e0fd0b1c8ba46a841207e85816720739d4b69dc5b0f4ba0985a070b030b4ce15378b822591659c0fa6ee4e69)
(br 144
(br 84
(k 9 19 0x9854514098e4417e80d774cb6ba5825148ae84211308359916878547c04cba42be11044aa252d03e37e95ef43c932a8941c5c5509b590fae84c108564c2f175201f95f0666cf2b24a463b8ba4e8d43489731bcda731927512191ac28e6eb0aa1421a9062ef51759682b9206c48c689225841ca9749cd0a32ee399e41a1f26250c6db190137722ce8850a2342e09e71951b685504a8db5b6252d04cba252359324150be5526107884a3896d205b60d1911ab8183e252a8540e2a8548c40878e62e152104c23289de75120736c4663129270a7319035b132b2244329f928ae86a2d0c974e6631f05a735f0c8442d251706d59398c985120cdb87f60627914018b32f126a7786fd975b9cc6437e9cc6a15059325c5939a4c429e0348c0e730f8280632759ba1)
(k 9 22 0x3212c902210a87a156d818441e9634ca39b036d02b124b0700c4235b687a3211038d34b04464da0767851d269a8e6dad0a7f12c1cef38a1471428bf4671436cb32657032d0f404e749236b783d3c0c3d0793cb4019d536dabe211724c861103815361428ff4f02e38065d03ed8be63b6e4c0f0a0990ce21acff378e856de29d406ac6551ee280756730daf259399553c851e83c996918fa6318fd29b1f4de0d4fc9b5743d0fe1aa215090fe2f9639170a25c1232050868a61779b42fd0dfa0a89772b9ea3d3ca5a6c89c75d21412051fed7c36ae80544bf8957d02de421c52f5a9b17c22b24305f2630a8c8d45f0483dbc963e04d1642012324b028320cb092e6cae42ba0708ed8963fdb6c055d06b12055f048c75d2f9082a3e462c8346be3165cb8a8507a7d06925cddd560f8f41f1ec5b6c3d23ef2d99))
(br 92
(k 7 14 0x542e030686b7ae3590b38ce30ada22e14d67fe812cf0542e1920c8db8c9151da2c568dfebd9900c29d6c413ed9ed501a94037a17f8e3853ad88269f06a2c06212086f90bedc70a1607f6e5414d80465b43c23008170aa311547a651a15a60611a64850b7d0c87a32c5c062a451125)
(br 108
(k 6 13 0x429cda69b175165f0a956e7094085f9b33c7fea7109c88be0985502734117015113171dc641890452c7c1f021972181496da6b5b87d04b45f0ece6550a9087c1f815b0f)
(k 9 18 0x104ce188c97c0567c85825d27c1a3f1a8b2713d8c8182a4f8340c0d5d233ac26c14693e0d03458b81cc731c0d160183b987b4b81954770a1a9d4850ff57c30cdae8e62bb5818931545839376265a340d61a146a2a068d554762751442024433a2605ef5033e3d99d3e1aa144c640c42849f41c31deadbd50d1d80d742e5437974348107ea14c6024550220b088ff350c482932059fab1851ec6a71190302a090d31a1754b525cd47e449bc7e5f0317025163f07054c6068b863055d0381a4e9a8180fd2c834633657ce18aa152181c738357caf93516b4c00c8406a0ab854c4659ddcc71181fe130559b09b582c6f13f2194289a8dc53c6b4d804fc850599d36d351a29866721214a36b204615482d0abf9794134d460b428856eb582c046b0580dec852109745755198417d858ea8505bca084f1e80d551a5abe27405c0984a3850ca8818619d1080433a634c330b52065a6a30317c8067a0700b9d4ba7954322117c040e46fa0547e20a17dc4fb1a8189f1523073416d8188ea44495b413ec7d9e2d136854b8c8185c678c6f456a08c9e5649b07f49b6b0755adecda09cc13ed568220818c95675a7c264f9cc5f237d81c284da09ad3c6244a740c5c04130b86271069e40c132d2f5c641104aa2e0b82e130ab8a14430ff52e82062096806f24ea266d642ca52140c324a56894313ab8c033887f6e307e4aeb21605e8fb9b4995c4210b9f0cea1c704ee35a6ce71fd95c3167953749f202da008fa151f42a9fb20476260604a4422810aea9e6e7056ec7f24254bb10f))))))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000400001000008404000001000000000000000000001, 0x1151151100055d5048515000000000000000000000000) :=
(br 129
(k 7 12 0x228aad4431bc869e06218d8c8861304ca4630a9ac6c071206c062a7f098061546d4ce849ea914ba2a0a949cc0aeec58282a1b3f92ec70a592fe260a8921577091704e6421d553a2a972a5fc2e0323)
(k 9 18 0x5f0885f24d57ad41e74968c8ba1c516b55f4f0d90a74136245f21168bf0a1b0f17ca40af48845207e8ce7f7301759108a8c41e730fae829230f888ff44c0a8a49914b0c4815e906a2a175d08a786a1b06c429a1e748461315079d2233a4e8b435168f86c252313c3f9dab0d1dc6a2916c52772e89b9b593a4e8a4dac2284ce2632358683e6b49805cc4ecb98419069664c026201eba1113859b0132cb6864541ab504d125b489482a45da908004e2520f6d12898b92e893f82fc864cbea13910546d4b80db3313cb386d4899436a40574222ca2c015092a64fe2d2644a220698d748c07949849e17249747c14278945c257b017e9158e5501108a83c3e2bc546c1b0bf52e0f02bd8210f378045d750c550aa2c152457a5b0ab180a52ee09a441a04cc4fe739d0b42acb8b3e9087f211a8f80163004db1a03ee21a0fcb5d0896a4908a2cbadb07c338a2487c425d4cb88da59089744d3a2e0897c05290348539964a6a48c243e975b425419748c5a1184cb243bb0c41fd2c8beef3eabc0fd650ace173f89cb83121248548a0d0b2ce17971b5ec129b7756e73a14301a8117c8ae09c996fcdba1e09fb1be50a026f2c96ce7e609a0df32cb75b46f4939bb8de2d2d878480be4de1a134f2682e9093d650ce6859b1924cf697375367b4b895440903cfa3e8a85c4c1889bad0db41ff4c24f0b899ec31899cc135f3ed9bbc5b2ca19685f1349bbcfa460c219593992825275f3a8903))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000400001000008404000000000000000000000000001, 0x1151151100055d5048515011000010000000000000000) :=
(br 86
(k 9 22 0xca29324522d3c8c64c322f974085748db62d449cc361f0221b03e990356093d40f163997cba2671d28e6a5c1173d164ab2d0391607092057ca4493197c352596c7d8a2d0d9622043f5627dadb9878028986c8623f317fc0fee4c1e57951743e345d6b27900a07f9fe44ff93628b85d3d234d0ff203b9d6e145d35814134a214c726a20151af7631185c31358a81b3dc9b6442aba77b3217f8428924d1644a15322113973150c7b108280dbbcef854d69b8c5a1a93c0bc23c83faed1fe91230a7533a60517ec981fe9e64f15ac07e44e9fe47fb2643590420a437325264454caee2434d74be2f4c41ef70bf565c33203f43d5918e28c82fbbd8ef20722ce864625a2e844936f0c61543fc26ba712f908e25a09a2cba46e11e4424a0a2be446758845a717082bdd2c4307e5ee359685a971b384424b0ace5d8621ed5adb4c2fb1f53a1ba8a7a555d2f8a5450209b4c432e85fae119054d43d1aa58f86a10a183f2e11b174be17d8d35d2fa887a3e07f86c1ef75a1a85d953ba2c08975645952ce9a7c22e7a168843647e81b073fc81fa5207b7ba6c138e958c039af4c0a9515078f6351ad2e5a35f0c284609078963e1b73059d3890b67442cbb4dee074f34c5a97190d3031feb980711968841442845c29d2be64dac96cc2d44a74338c8b43c593d8f6bd0906a8a086746ad3616b1a63230866253b2e0deba8b1707a116f658871e8898eac2eb7b2c1f4c3d2a81fec923df0a2d64e92cc2718452e33a66983159699bf4141f0883d0ddc972dc624324b6d64a20d4354507f5b326d61ec3f8fa65fd990d)
(br 90
(k 9 18 0x2f81c3d0be52a9230e27a5f778a4845ace049743d210397c922e248fc420881c922e360096321449ebd852091e9de42039197c212f8247a261e8d8a881119b5446d1146a2336aee24bb4bbd06a45597088a362eb242a962f908f62ea58853dac2f91885a60a04db4928131c92ad4339976213690c262a2f81c362163029160d8859d9215cb036de0326885562d0445f2308be422d13084145ddc2498c1c25ae9080e0881c4caa21964e242461f8842e5f2d57013e549b69ccb2db36c0563149084fc81d8db6971b07e21148265514a2f2cc61082b38630880c4d17924604c0a9e2117df2531c3217e9c2613dbadee819300bc22130bac6117e8c25d92486148b57c1715ac0513f60391724ba1ac8a0a132e8a8f489109480f1c320c9121903168062e448b43217299731c0e64c4884ba037bb31da7b890cac8092eed35a4d120866d35bb95eac97149b44d2642050141b44366c527e4e212f661001a2e39eeccb24d9721812e2dd87f6ef14b5832c563b64d962a759452f20225812bf320180699ef189697adf0090c4b0987e4b99111b0f)
(br 74
(k 8 17 0x6be21814035fa902d0f97028844f22815cecc1a8425b260d64cdfe184263db86743d9753c52420506a51631496c99dfa4ae568147adf3bb7694431088696118841685ac9d0797512b225c644b8c814be29184ba12423187a323e4b83ce6361f832632a86db2c597389682d4d03dcc430a814421084aca5cc8599288a610f1903c6b0c90cd4c31225d678e452e8841687af8281e2517c06076b9d01)
(br 62
(k 8 17 0xd40a0d38a940698c0d52af82acb946a9749a0344b6817c829346aca6114821315b9345201b9b583fea4cc4da06821594bd99bf56ee5398c8782792e4c1f910e986d935d826d302a8abb3688e4d669e21bdd66420dfbee37f9dd2c21050d405ac5925d76efd30b4e2d3050b3a61fd72886d3c5268c9a6437699dcc947b1c2f759890d40a338ff467971c6052281f97191ac82a291e8f86c0df6621f9779155a435224c3143efdeb041f6e320252e32064247e71210b2191f10c4b0806acb0a580ca4889de6b5f2d99)
(br 204
(k 8 17 0x2d1b4341aa74c694084c45a4f0b46b66616d0f0364316b38361887c361f90f02f90d02884aa3dcb0840e0508524be2e0d47e7161338e23507a192c566403c99260d27e899d325d9929a60fcd6822d30b24a0ff0572507a65a2ce521288be739878f4991283ca56c00c3c4a996d0d81a3787c0c69323d0aeda55c5917b61a0959d34e64c8974f2c0f4249625069087a0d034a293a2699de5944a645a73675f171907a5f038a8b221042960d2fd9c45c9d2cbd861258f86c525f35005590fc8b3b2ad43044be5a05cb605fac2f702bd82a1ab6da61a5b4b338a2e92d0d5341e4e96430954dba6f77b13cb2424b01c6a9a05ad07f62dc5930c2259120e55ad07ac83fa5b572501c2d839754ba6030b4521e6083d4aee73016b)
(k 9 17 0x626abb03836f3af81cb4050d4ce436d18e9f762eb08a4ef27968789d09388623fd30f823078292e7b2f8a4220f1fe8be15078986371aac34521507849a8c72496c247e048f454354499c2310828683d0c9d1086c1e6117c5cb415078440af70541e126983a5cc8d33512cb417e81dde2a914c22d1fec986a2d03914064e92caa3df1c96638ff4ed934fd3b3253bc05f7b038465c95c726b305c5f212c88ff9717cad3cd7c340d38824be7a077b31990080a2d01437e9b745fa0362177eb6e8bee65660380486af81c525a228fc42bbef014462e9090f910bd886111b9931005d35b9b442022d49967b4291f82a035645b52462d835ba2e23f46f459c3697c37320ff40a25b31320118b8c5f20096ad79d5a00b7dce008025aad0b40212252650c255682bb811f3ea621fdb38df27112ab8687802d162b98c8050b92815149548c232e84494449cd7c04111b2740d9c092a84a0a3f5abd8212f87c1207150843e35084e22a2e0850fb590fab5ec030da8a5f4cc9b145681a642e019d224b25d210292b08046ba110531054d47e2e8cec7592b5ec3e133257a2532011a814950c75a18d42a11fe1731c55841101abfdc0a4a960397c3502cc82e7b2f8d40a072500a4a965a2c89fe65368355e2ff55e9723168c2131712e8a30898040c453092d5eba3d9848a06cb81531808292c1d3c0499c14b618a640157a64120513d1454637d0d899251ac0ac93a1b00d0e4a19e1d5a06c3f2059936ac95c340fc9b5320d83f326c5184975a0f80422033127745341f10bbd6213f1cdd0301730f6b))))))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000400000000008404000000000000000000000000001, 0x1151111110055d5048011000000000000000000000000) :=
(br 104
(k 8 17 0x4492c4b2f03622179d824aebf0aa047cc7258bc2f1daf424ae81172fcbf1717e870997412831f574d104630abb85ed2bd2bdb889970285727d8c69ed51f116266587f563622208048d3b20c241f905ac9f918c77ea31bad3e8d13fe745784855c55c83bd03b613f57b0c2b82594d463048d674048d55c9e5a260676a0c9a459163505acde9c8048d8ba069e3f0e4394f1fde924bcf538b54120488ab238812eb4fcea08187e1f818db483c8666e7c7283739a4411f9641fb2c529a2605532139f269cde93e4d136f4045db40da653131aed84fc5e114c5836b0547641b58581357859ac638309030d56a4b0580d066b1b194fe832c984e6c92cd7a064c4e606da2f01164daed598599714c582c25565a2d60b0339b1)
(br 174
(k 9 19 0xf86c063ae5cdfa7f131d4893aac90a031486532091fd9ffa40935926e61ba9204766d10e250bf4e24ff0b3191ae1832eabe628da2785cda0d940d320a84d961f9ff542e1882cea06279d532be3eae278ecc31526c861d4f3160a1084cea3b01a543b02ae8ac290a42e09d45907c0b8e610be0a9d9733ec87f625cce61d941805d973a0dd3826b770fc893a9840c035dbd32c5d09b2eac5d8d204ea15029cfd422818853409a7c0d165d32cea5d1d4240b677a4e90b1235816cddea4b3007672a2cc0d0b52bd576d15d3617ced0273950e36625dd30885973d984b3676d1904c1202426bf9e429642f9756a2b2a2b86a1903b309fe190641fd9a8fd6abe2eda184ceda697307c695f2e8be04c940bedd8da7505e0a6d311dc8fb348754db88327585358189e3535a740a2f663f8da6135d2937759404e92599414c8af8733eadcff26591d818b222c7629590b3a4d529851f214523608b66b2da0ffc3f1062fc84974263b036a8be17d1aea17c93654768bcb07e5f91db2c6db46d319bcfa8bc9348067d459cc055db4817cb54549a7d45bbb280902368643bebc3042030ef9f04796d830811db681a14c9659a4e7aa912d4da3202ae4f9017ca2cfa1b9913e4dab559269d4591657cc50fed2627e966ec32020b39)
(br 198
(k 7 15 0x250597a6ff4c18060ca4d06122e8ee1b4a85424876a02349d8ead12cc7161decd82ce45e8c8ba09499ad860ccd86d3a398506aa81a390e504bd748e77e648b058e47734aa473063695405349d4c86718c7fa4f23e53ada023b57)
(br 186
(k 8 17 0x8d0a9087c720639e09155f8a5170a0d8f3d2594d88689031cb68d68b22c5e256d1d46c0542ea424bf01a2c1f18895b48d0a8487237372a1dc856a112fc0e9425e782c522d85d940b8587dd2dae604a543652b2a0576731ccaa5a399a52a8b07e04a4210846273450855421018fd75b404679d49642390e6850ab2abcdbbe010d4963abd5cc72554c8e6554cef82d79012f1b44da25d2da99132541f3aa644f7c460c9535a6d161b748e4973590ce6098303aaca1463360974858940d898247306da045523639df17f80a030d8d786390f2bb39b28aa5a48948080b49baa25764b830030d9080836c37939b693e4654c826bf213685595503aada020fcca7aafcbfd50b82f02b23e2204a246a2d1c46aea4b0357)
(k 9 21 0x112a9fc7615398e4088bcf33e0d04c1b7e0f8a8be4fa162e0ef48125884590ae38415f5f96ab8d22666cf20b34ac84f09215ca791306c062d109372e354c9e564737a099cc4fb0484ff22e54e6c34c8545f2218246c732340ff04a7427aa1b2104d1a7313fc092f088b87112898240c4d858640b3987d4b52ca33c5fe9513dc4d1192142ce50442b1506cfd274d52f82a8162b3f617642cd9a8586016cc4b3752019ac1a832be504032e99e33e74ea061b1302de87e5582426408545f255030fc2a5fd51bec0eeacba0d03a904d6aa95282aba0ec9fe073e0345c039f0a5bc0487d740a95695ce9f038d770628a551bddc27fcf8d80631e9354361755ff3f7b2a00ce32abd12f3ed52e914361d57c0c1b1bf5c6cc2d309ee1413388e2f64a96a7173835dd74b50985409a7aaddc5c36279bc0d046432d56266b27ed06bd5481b98080d388fcffa5504a0c33ff3c4fb0dabccf1c825aa678d8086fb83bd0cf0fd8bf23917c5202bd13fe34032e83fa01413664119026547989a54d63904c1b78720176402ee8e46404f23cc19cd95dc733caf5a49f222432278655ee235035a82125b1512061fc3114894eb0cf20736088b4813889b7513033cc18135f04c1225834ba2f91f04c2227fa059e3a896f2715913671ab1d84d9e09102110cd5cee1818133aa5c764e8485ff79030b412044fb15fa0913ed2aab09f6f5256ad9e815dd50fc450be412211a898c38a1f4e86b124aa7cea0d13fccae21be46a1be585069f6b0301576d)))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000400000000008404000000000000000000000000001, 0x150000000055d5048000000000000000000000000000) :=
(br 148
(br 96
closed0_0
(br 152
(k 8 17 0x30898765c600b8dbafe56531fcd25b04fde32b254524a1580b58e43981846141516c26551b95976851bb994c950aa0f1bc1e875b95ca8dd64e61a8b486531f05adb95851ded6a23906d2adb33119900dc67f0094c0aa2f4d460312844313c456a31a81b284f9718b35188815a64a08a9a58cc2507d4c253929073661e12c0ca20f089944201736b0220d8041f66725788a30ed8546f65110792c286118a5c0a3f259d2fe219921b3f288cc6e0f390544b856894c723e731199b1)
(br 100
(k 9 19 0x37059541f91983e5fa97485a0b9a85fa550f12d0d7bc0c8ace158242c9cad990bedab13f8fc271a5d6335f1f83f544f0f86d353fa740c1e8a2a8a419059c456454e81ac47a261ac9c1399c1646b8b68183fc45f04864ffd599ad8e5e020c1512dd0962fe3ad62fe6d670e2b17fb3271440a111589be5b10aa7f25818f4093184754369b96c2d1ee399c02a7ec5feb7f13276b0dc60a8ba5b4d25b0b1ca09c85fd7c233236542d61fc9d329b26daf95143396c2b6b0593a66bdcc270c4661ba1058163be435859df225c70893914cead7887f198c49d63ca1ee4547f85c0c1342a25b1cd181700a896d62a31c8fe406c9c0ce6394aa63278184b57818d87c022af8855030095ad9362b1c26bde4f7886a631f0fc06940adac9e065f109fc725ba319d5a2b00807e2279fc7346121fdcc622f8be52653180ab5e22b69d3)
(br 156
(k 7 14 0x5a2108495b3320f85442161b04c133b8bcb46f058bcda3e08822b199138d9587728a1ea456188be4e815b2cefc4a021e81b117f0c832c5252cc624ab4808591ccc8c496490ff2912d87a551724888191c8d664bc32a44ff269292bd30b6022b4c81b158b6644ab300bfb0c5b0b730e42b0ae649e435897f8845592f4fe16d316418adadc722256f1a3)
closed0_1))))
(br 152
(br 156
(k 8 19 0xb30390409039060c4a3ca982272008830629a0c82799888ba81edc453660e2b20826650dfef22b831cac8750942ff3a8acaed94111a30562239cae893788accc822350ad0699091bc6a15889320e1b1280e027f901f9112b81c4a0143044de8349314026c8050c0895ab56689009a807094f08a050892664563e81c7a621087c235ab37f004fe3d8ac455a90dfc463c2593d649431478440ea604dbcfa4ca5c8a0f07a60542426d32794cb3479a707423c964f61720c4a53c9117508a25e3cf25a7b313f964792895d630625a3270556a430ace4260ad324b0516e820a98a18e43f8e45f2c7139f04cfa2508af20a4309c826239750f)
(br 96
(k 8 15 0x11459a28bece62b0b3850da8506225a34d75ec97071cc9b2eb4c04221766c25a66ce15ec7f2d1cc034206c1fd7681a64020d64db2ad856b252847f35abc0316a3ef441107fa255083655308d4fe620601d3530c692d1331565d319ec22a11146eef508bee6c42a0c93d26631750c43e18a6c0cd61b936068fb1ec5674ac46fd438b5babff6c94cce8c45698f6d6832086157938b4e61acf64e1b399a8a15b8b49e0de22b992d4aa9939b495693009746b518f73616c18061c78a1edd2b326613622691bad6545633390d)
(br 108
closed0_2
closed0_3)))
(br 96
closed0_4
(br 100
closed0_5
(br 164
closed0_6
(br 156
closed0_7
(br 160
closed0_8
(br 176
closed0_9
(br 144
(br 106
(k 9 20 0x49f1ac944290f886fd2e25c06593fe64c42f62b2fc5221428342fc2b4abe07069b40d3689b7f7ab2ae13a979324d3a35148b456b21b6e5f9822114f1bf83e52bc90a7903417cb6de8b81a93c0c3f8e1b109e6fc57b227a5c5522d68032ebdb1e6c27b9ec52a6b3b4fe1536e941a6b570bfc2d11bbc04203b127ef683f20fef98e3b70d93b302e6b6feb8c1a160a8345f63d99f617fa54ee06ded8e2cfdcaa4649c582ef6145682d2a571195a0b2ba6a9616fc13dedadda25b6cdbe7068db570bc15ea945e98c1aa5032eafc840b3584c7ff3c8bf4f3fb6cb4422e2ec0e6d5f9653cea0b72cd803f1e083fb182262e149544d01debfc9a940b9fd3cea0b72cdafc8d449d358b4972cab6ec2c81d3c52c57282e6c3de4afc2d3cac8bf4f05cda8864b18a42b2627436d61a4d90bcb82a55fef80d9a9d7944fedb7e90bd1ffdee5502c9b589e452c879932792eddb3660ffe892e9edae6ceae5a124cf7019142ac9974d5ac0a4310a4f150b8f72ab5acdec0a24cdb5ab377bd52847db598e973dd9ab87b23e46d7fd8577fd86a95ae6c57750650310964c723bd7fd325)
(br 158
(k 9 19 0x1900a9af20d599ce1ac29fc21bb0de27ddd934eaba2d14878be2117fd26013f95a215910a5f19c8cb4750121484141f9690e59578383d0c2310ae84f1485dde9b59029cc425ff8ef03b3ab5270a42e286300c295e4f73078b2ea5a264a1f87c7a10af8211e87c64799d39c592a8d6541faa13465dd0a0709044c71ecfa3d078d8b47e1f10f5a187a3fa888426acb540e21230507c2ac7af2a4732257c84171cc7fa850fc7b56ef2d15a3235078bd568cf38f81c4e64d509abc133e98e7f06af9083c1ec24e243088c83c6a3e064eb57bba6d0c6cc45dc299d3615aee0f090686742ab5dc95647f1fc0e2625084f3925d3a98f5e1cddcea0a5641a759be716614af0881c230f8879dd20d87510252159398212cab65c9767853f8bf63200c461f0913d0cea2f9ddbaa2026bc260c80c421e09bd4191f168329d6eab40c2d0686c1c5103995d6095d7703ebe5d026be5d1ad48ffd77df17c0f75bd8baeb619b59310be2d108ce0f07e4e235313cac831130f8b4221b03bb8bec710cdcc9b22b5d6971902f975a5c1a9e991b2eeeb2d4285a0732b083e74240fe9e50a0b402d5093b8c23126e144e75fc0ff4c29700ce9a90fb167641e0f8b4026a1a87cb61939bf82c98584ff008149a006011507d56033285d24653f0907cfe0f59a64b6310502e018aac9cc9a0087d327e26ee2640e7759952b)
(br 98
(k 9 15 0x3526c4232651322879ab9a8245bdeb562c8abe156050d00d3f21338486450299dc5b48b0695d9574573858a434d914036f95d94c4522d85136a15f639e44adbac4b10909832b576aba6c5759b3005364b8583142028513c8b565908a0f0100e5f2d23006841407bcab4b2176ac0a9e4500a022d01914b2bf2e0bfcae32d06abe028a9149e0210a4f7380b8ecd5d5a7496c9a279c6ccc759ef916844f0cb640e0b407dd644c01d3d3ab2850f727a2455038ff5652e0542d9aba874c4f003de3d9bf464c775b38eb4e916964e89acd9cd928b64190dc5d63394806556d974daeb170a852158b16eb21a79988b2719b43f21450a5ff5705f6519b029289b04b68949b338c878630c83c456d798de07f55adae72ff952b736c1ef8dfe04a2fb0cdea941e0940db66c8b31a10b)
(br 104
(k 9 17 0x5081a15e705c2ab601862b6162da442e35a2ec4361e04c0d16e90245f6731ac1714854c4e60d6d04c0527ae878f404035b446ba50839e4137302a295925de4e706399961579995103c81458bfe223d06c1f0d9541a22011eb580c030a81a730f8fd16150b056640f2ca2c2a3d17090541a044342a3d1f18c0e1cd52896c2e032686c072c8f62c1113c7e07021f4b6063d731301a3e12d2e360e2c8d4274c110520e1f0b8587b3203e982bb82983189ccf20b406f41b16cc8150906a1916848ba0340898086c016b02a0e0a05424929701c96d600854145c5922814d683d3776700619313c8a48357802625285a02836b590bfa0160ad83e1b02d0935b686d02074207caa150d81d645ff068a135acc1cc86f5b054b7d20aa35246b0987c1a2cc18040702ee00d641a5099c62418f81a351b99d395)
(br 84
closed0_10
(br 88
(k 8 16 0x79508429e97c8542109843eb75a42a64363c968790ace042290ad6cca686110cc80f4c6d1b664ce1a0073dd6a6e674c1e71184421fc7e2f95a8799d0c216096400b08799c0d8790c32ef3f0a442e227120787fa67769a8060083542322240c3e3590b681a10c2b14d6de10c647306b795d941baf0252e2ae29e4d65a9e509e40e150f4f61503d68895d8fd5e2da05bc64cb884b40c639b4932e221e4bb4c324b8f4b337ec283d9cad0421fe854f75a0d991cd0e1ea1434b)
(br 64
(k 9 19 0x589c44a1f8ba4ad9d30fcc804038075900b1844da005b5773a0525264242e9083c3e623f6b05c378c47f6ee0fa5c1b06b8d68f70aacaecf2b3388b359308422bde0525264211280601790420a3f12869cdbc5959da8789775ccb38c8670a9f884213887d74dbeb0421088c36644a08878282ac53acba0f3f89004c2250183cb33a860541e21591641a793d8541eeb43006c20c9ac2e212fe4388c9e45fa975d36c194deb4592a582f963a84c26b398b2b3195d82e736525dc210d130eba3d0f2b23d9c7142fac9e4791140cbf421ed7fab33c87f47b0b9e575acff624d2c7b0686c42012c80e0f019e52c289b74d4abb3c83c5dac37c9ccf2931e6cc65bceb0983c4b5d81c43796bc7254f01a329d1499c013d97697d30280a0153b26f2d6699e6cc4f59257f1b4e27f00a655d01dd92eed5a9e46452368cf4a5e9183c2581f2eba5f049085517148543f0f1b9985)
closed0_11)))))))
closed0_12)))))))))

private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000050000000008404000000000000000000000000001, 0x154000000055d5058000050000000000000000000000) :=
(br 92
(k 9 20 0x1da0bc1fd00c463fba572cd88b420e15966ad978fe40075207d9280fb0fea8a64c508d8b5b4a2b6b5182e8d00f4ade05d7d150380ede8da5c705fa0549f18bf6670adc60fe895426725c03abd3256de5d1a8954526d6d70d2e4ee0d0c8326729e2856bd6b0bd6b516ba7b743f906f7a1fc82fd3d954ba5e2987f21494d842649350547146370fe552569b438641fcc688c229ad3256436b81b2e9d5432e3f1907f20c9fa8f8c35044097e40a4323a7c6e5506aa9692dadd2a370695972991181b5f4a4c83635ea40fb6b4cd89749403ec523f11d88521fcc6956f63c061c507e7648b426720b949571905ae64994a8fe4469848ff56b786c6a560bf237c9d45e430d8a6544a1fcc7a680a411ec4d3f1dae333b3694d664a12c86907f617e8069ff34cd817b445a1a52513c7f22bef4a166bcd329a771b8ca232bd52b98d508953223b0846ea509d416963c741515ad4861aaae642f229655651051321a7556a8d049b518061d17a0894b29e00cfa5eb51280fb0548b4a533525456f6d617894410aca6256b1b01f62b21bda8c1c8b055ae6a4d97ae835176afdc5d178995dab050f9443607196d)
(br 96
(k 9 20 0x451548ae10fd8aac3f90fc8a532a9746c29049544a451e855031ed8aac3f90d9a8432294dde074e0184a0ffd16ba09992587ecaf63292c461b00d4a7341045a74492c0ddc1aa28154c3f9470a4924b1188a05411561bc75281b03ed0c1b1fec6a01575ad5f22f959903e7b2f2b89c8e3f915e296786c0c0309250d143de0a47a1fc8fb85144550828a14377da88a229485e2701bbc8b1a3d5add8474388c1a3f93ba0815019382f01c6ccad4b51391ab50fd80d94b54b7b1d176af1489d2e0612d1206438356a3e2307e53032a8256a3d0fe46d0c1bec48e2abbc1faa10f81b8464a65624cac48f9a1b031ebd8524535929a80a08dcfa506a28191c7415ab4d42943fb5a860d2366f1aab4f74a5b07e8ab431a92ac4bee4295787e1be47a1325159ea910d39e782a1d84c963f149942932e693d880a92d887c1a07dae87f22bca6c714819057a1fca385c94d95324b03029bb0192d324e7303ec1a5d1f090a55e57ae8243f02e2a73a5068dc99129cd745d1a8dc1a139e0f5953356258fe429d6af46e8e3ac20196c2747176230312c36f65788c34945e1791c7f207f2534504c4e12c68358401928bc1b02b51d03515dd92c2b359181822b1c152ac9fa8de7a061b7b1941a3e2941a0656a38e8b6652a92c36232fb94f08e2744c397273238dcd4473d906341a3bc8a9e4119d42410d1429e45353d14cba0f40c13721fc9cc27f974347cef23e48c5322ae4e6472f45b5c9cd3d9e47a12087a5d17a347c4c530bcd44a97a290e379344521aead939cce1208bf68e12a243f90d1b19)
(br 104
(k 8 19 0x6892386d437232834526e86cbcb9448fe5640693fe417b4481f673368963fb9669164e8680c7e6d03ec1c64dc81c061f87f24106b79cc244520a3b080187e231b449ecc45fdb6836e53c1f8c47c894e87c4e5c89c96d6b2ce6c8a4248545e121fe98415120a8d2920683ecda2f99350593fc85e615b208fe54a24572150d47f2b20fa28b90303bd8b90323e4039d61255e6a91b0d006090d039cc3f9370061fc81c4ec2116e44e1500c8e4b4f209e9724123a942b8fdbd961a52ee321726a6b0cad6453b8dd3c0c2766838b9369cc8a06076120853d1865cc6a1aa8c6c3f94753)
(br 98
(k 7 12 0x27e19b51864c48997184ba04c3a76bac9c3f9314f02a2942708e86c0fb26cce1927ef0034493cc40fb0fe455620ca240a0c97419069ecd93bd96408ff53fb914c26241030f812f7a6e9445411d0612504886235d51f780303a869b31254f2753)
(br 94
(k 9 22 0x2a7fb2aa5c6d068d836a1450f6453fd81ff40c0af6611097486de218aa1b6d2fad3135cd70f516553be5bc0fecc4bdee6d3c27e84fd0d0e55bd0809edbb031749a9b1b27ef3644e3d835269b01727032e81dbc550186d365e9e675910e5ba88b2ae0c4b69a6fbd2503fd6c8d5344eed4384eed1fca80297a09232a3fbd12805038548fbcf6fb2c5503ca9ea2fbd1565d1aa6c89562501e954ede2ff0d0dfa0a8f5854e01bd86a45a126c0317aad0e2ff0db915d7213c3849038189d561ec883fc97ab784a1b5d1bf2c3400c0f9e0ff658125d03b78249fecde07734a2ebdd0e4d14adeab1bc7f61a01dbc2aab41bd26c47f8d4b2e14095434bddc0aad9bc7e1186c343eac91572252f1fc9cc39974247e129a8bccb17896ac36da1be1fb33d5f2074d27f452aaa040f2a00d1fe01a442a09108bd54ab8103bb89fd038fe4178d44aaa468bc543d084bc4b56da73379900303989ce942752e3522a78181cdc3381f5d0d98a656c9c250943292a787d32061fcdca98627747)
(k 9 20 0x1384e9ff2f61b2703114aaba4d9781d3cef2ea240f4e00d8e891bc7ff5d03a7b099c612789e61031f4277b9840cb90953815ec9b0280611736d77b93bd8153c7ba70fc03818256442c2de0a914af61350171d80c9c1d7237848469d15054894535538d82a6514a040a01d5c121a0fb1aec733e52e9e452ed846a2c8869c45a5c8a9e0853fec2219169c4b350d5d0540a7b0d9789e070f70381a7bd86c4487fa4b0310b08612703ec5e6adad609ff07559b66c7b01cba961ec2a911383868dc3f90509426152582a7b25d893a3d87f21512a94349d1d2581f60e05d2c6e894ba2c4a15098f574250fe4f6210dc552eae7ad2e0a4b0a84b089d09ac584b15525caa2af0ac455488548c5f95d3512cbc0712884095d1640a9d36c2a1b3981f60e398544612138147a5296449ec2a0a9147e07d838de12018846ee612c54423f5d26d3a82c2136065d1bf407254b868f6974e2f05426329341a1349a7584ce1f834e66d03ed748a2e694050fc979ab5cc84a1f0fe43d1de210ff4c4da99014036d0fe5055413a64da07e8c7e15538940fdc4b8d7312c7e5b03ed62084fc9c6c2535904da129b43a650481f6263d0daea180a13b5954ef3bc81538a9526718b349fdc67b5bbd1495138d818030286c3ece508143e463f5d350422e81d73de6207d9148d729b505840fe59cd6114d4860fb1c66b67348ce39d4ae49f21a8ce6b3177a50075383f44fde1fc91584398287e5d39b09ad051c114126a5d1b81c0c00c9cda47a934a8c0fb1b00c228fb851cef228e82da3f4c49f342fd845032e8963a0d85d1d1fe4681f65d024963a2ae3414f53))))))

private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000011000040008404000000000000000000000000001, 0x154400000055d5048000000000000000000000000000) :=
(br 106
(k 8 17 0x139cc741a3389daf060ea981f90b0176e772aa1c0f8292c9f7a0d234e6552fe94409ec88c1a7b0ec78e62b1682d2ea6820badc5fb31a1c3fc9b482b743956f4ee0d0bf61581caab743de8365405f6b70fc87c820ba34ab7a3b4d068766306c38760d2d0ca1f17d837342c2301a553ff9150544e45102b0b2339508851e0594c568f699f02d4117075431eb91083887c2c569a22c5c3ada9f3937)
(br 88
(k 8 18 0x6313218318fff92266521a34f4523b8268763009c8890089a572c4d319d8872f14a540c9c839cc231ca731a730595de8814d5b80c8ac6b1a8139138162743871d82e121a1c45e3b8d0f85c06582631748848bc762681082022475d26729a1e06b14020f0c14fe87a090f7a138a47407807043a2603c04ed5cb530884354f47a443a10874ec790130e4d0f1149faa5110a3e5c8d1e8843a0143002e2210e93ce5548d40922122343d0c7603a0456c1079c8022b519f)
(br 92
(k 9 18 0x49f4763e8a754a29115816b4516e2bb20848b9421480f9cb438e82785aec04de1bc9f6d106a1d0c2b2742e5443298adbf22e5127e4404b7b2ccb06b7e48c1c452183e23b508abb0b1253c5a29b449ff2d4472e825e058a41fd008aa0bbb03707a710a194c02a0e8b883eb50f4a4710fad4ca466a15874353385c7c692ec51f91401468aa63118041c56452346e2906eeb897697228282f148ffc8d2105503c3a7d96443e0869ff3d8387c7e2e4bb848c2c8d0b73743a5c1c5c06b1918bb27fcbcfa3e3f411146a7b1765e3e3f00e82ddd1671901d0fa4424dc8d289dd0e1c45a46416907cdd8c608e83a6e51cb25c2d03e75c179aa74ac2184a74c6bb0b10d5247f8f48c5c8f039d83e1aa51092d1d9f53522010f134c6cb5c9f50e20804415c979f4dc760f191311427e40ff3088df47a074587a1719f2465e14852ca7e14984323f350b0e163839b48a1602c8b2e3fa14f08a56430bf6670b8f81046265db5c052a9f5160f90467d3fc90dca4147de8ec2d1aa3c361c0fcff2490b72a3c4b93fe3547af40e162fb4d288a2009be042f07354a200846df0209699fcd)
(br 96
(k 8 15 0x240d1a9255407f81c923f065058c37268340cdba0b785e29733b4e213334e26376c88910b399785513ec6b6e8d0d4863f4d016573098c24770e2e2dcc48205a68e60b6102d238e059ce84dc651383f67704c6e1dae61c1a2f521d8bce2d55d8a42917a7010a40b139342e73134a59c8da90e66585c14a4122fbd024fa6e004055a9692cdcec743537886090ec13ea49e68164171010bc75ec17dc8241a61c2cc904ad4b43b9a1bcc6412d3d0f44c334b49c0219208ac1d0b7123)
(br 100
(k 8 17 0x732da51a4b9e4431f9f405d54885fb4f410f0b59a04ea948ec29348659a0f0140fe309a5714e097fd0e8201e010bec9e612b0adcd0432cd511f07e1e4583c82731480e0f14dbb481939b88e63995fe682161841682670ca18f89d24898142931e8837848ec92b7368980ae64fb0bc531a0582b6766a89a9682b84a2c3c3b03c4d028d0398c0419cf21918cbc4d1a810f038f572a30e2e33804078594604e65c8bc023b8d2102e15ab5454e296327f40212e3d2d412040e13a268d4d5ba08f42cae790133e52d246398a59639a4412c91da68ef0e010a733c69cc2e0a7d5c825020b9e4c2a71305e17050bc4c13963b691d)
(br 70
(k 6 14 0x4f0e0bd4e63d514902272a8b80a4f539029a4614a450f3ed202bd24c0e271a4037342172128117658ec8d29398e93a6141)
(br 142
(k 6 12 0x19e4910a9c9e408dc40b49dc6f731a2761c6a1ccffe5e1926d550911dc89c2f811702083f7cc6e5e5713e58022d04abcec6929)
(k 9 20 0x37ec6202dd5699c0981c375eaa4a23f4214e0d07ec9c48b2e7b03f2711bd09e4a10f209315087d126122fa94202a25a2f227261e5b3838a02320247e9d09ea6840ae5d963722aa9e402a7fc8a3f2f0bc09839f56a0a8918d3f1c52a702465138685a9f4365c1276a7024be4430a265c3084a26ec5d8642512e231cc212a7449e50c31d76128145aa8ed129e3f17011c4329d0e65e6329d7617fa8c73a6e290110ecaab1384e862265c7a17e9d82573220bcf43109172106387651f7542e032e2020e16a0571048681c76ae034048d06d093bd81e3fe92412b903c4c56048bce62714b14260209a34c63518c6e091580aa4e6034655e922e3e1604c8f9489b8732d2296a4ff50e6050917898792248d4ec8af93c9a24bf08151fa737107a717592c02ddbac3212008656b2e0caff4073b489692e3e87137fe38ed76a1228087c71514f0240a0725a5c168787c648b1bfc8a074f7b25c1200424c67340abc016ec3ce2268b170267107e8e50126b8dda8fd51612b1153a13dbfa1953e440413c1f85763f00a9de15d96976422e00fd714e909e4068b88ff148bcf65fb3c80a1871013853a011095e3fc7218bb087e4e81fa91210bf62ff89fd13e53e4d5b81f967d8c4dc046407fabc9e1913c027321876322e3e168209834e229274132f378a47a008d5c512560accea7050bee457ea9c8b1e95ee4ffa55ae7246d138980e6081d225e2114848588204aa40fd85c0d6585c0ee2bb3c8a429a901052d291410b4323))))))))

private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000011000000008404000000000000000000000000001, 0x154400000455d5048000000000000000000000000000) :=
(br 140
(k 8 14 0x3e812b50d2787596db05a021f064a60a4316c9a170e94e0c210b41406eba18642dcc5b2693a396586d0c319cdbcca0d1f052e60db503a5b0dbe87cc69e31b6d9206a1c9ae2eb1a2aad4145c47e5a1903e3f2d0c85b98984d3989a2c29b50ec86970208664364b0b2169902949e4022040a310b4880432ea73b10146adb3e88728b19f6d4363cc0aa9011284232534cd887521a0d35ae5b739f)
(br 154
(k 8 18 0x682ecb00856542bfc4fb4fe581ade5b58817cb37875632a5e0e94c0206854da0ea9a081a1b01a52633572cb6b12f0741a21670b1b43b320e96d631e0e81c9c0109c367a912b090843e05924ca6d3a8820b49212653e85882ea46c7978e86fb170fa07c97a7cca0e80416190b81e3c56990d3709f21f0e8a4b56d077eb685a3c1a0114c426d410656a3e28805950c00834562594cb5041d0f9dce2168f5882d580e86c5c17cb07024fa8d1e91e0e81328fa65512f0a8981a4787a2ea71bbdcaa0d0b62e15068d829170a69c29632d07a3)
(br 178
(k 7 15 0x19a0a00e7137d9782469248d88169918f23e0c3788cfa0e1612202510d9782c0f2a0f91e991507e34367d18c360e320d43f010e47c3b1b2f2b0120eae07ec37cac68ac2043f6753e9b8248c8d1b588c6890a41aa35b8d81537010701a5e1b008a4f42f224c60e17825a40206b2c3e01a9516d)
(br 106
(k 7 14 0x439356205a3d6c3a0ea44d22614c4e3a14a1c762505143db8b87434b404a88d20d1d16a16158a43a1bb76d391b46f319bec9d028a61b1c8550ca7830acda7d2d551bc4a0d8e4171d5509230cb06aaa2474dc271bd891e395b07)
(br 98
(k 8 17 0x369f5543a3ff0f306b7e48c60d14b89642a18c1adef61556c5c9c188f884290d43874cb6d0b03da0c2e5a4b5b2736855e491009b6c417439646e6b87db562af1312c0ff506813e9cb685a433696764315b84a0137799b5e41fa04023100ab898d04e4a65940b6a68c819348dc4a026729c389e1540b643b1e0a635020b8d8461bc15b8362a049f40ab54096fe63a10f24926d4685434a141914875b8ec78590e17f905e640bcc2d6c02436167253b12f)
(br 146
(k 9 18 0xf93854232584d7d119bc14053486ed469b906aee010d8a8127d046fab58d0aaa8550de08fc4ae48fd22834ca680aab41a899623329b4a702cc85c087d8d608044208c3f1a810ecfc2a9a325e0df6cf5ba4596166905cd2134d25a0b86c460e42c4ed23ff6f0b4619913e6441d075bd2263cb091826591b686f170a81fec90e82f2a57e82d4a8b9f4a5342a98c2d2a89d5faa7234ab4828170bfdbcc68d122ded2760e0f874159aa2e6d2d65874230e815ac9687417294d36828ec1d5c1d0460eb3f4fa9a150ffa0042e9a1d8d0aaa8059187c2e9b025e074f4e24495534569903246720e6e09e440e4763412c91d98c4e6905cbf2b73291e170e8e4dc1c1f41426b3c8c2e4932c68463f810a81c2c0540cc803968ffdc267b482d01911549607950b502230a8460e171e328ed569160825918540e3ff4887c01778d2b0461f8d0a83f64e9c5540fd8fcd4cf21a0c1f99770c48464912a81d6ab71b2f87)
(k 9 17 0x885ee16d10845a250092c56b20a8860d6c2605985061968863232d005ec01119f5642a57e80bf9809d83f6f318bfa36008bf257d90c9229b10702d8f0292cf5021a42e0a522a84637d956131f08c55b483e4b2811714a18e29960b65a272409556c4c88c11aa898a4df1a1707c27020a5e1381f21ba2769128bec2c410f46a7ff796881fe059e41a5bc9c92133d2bac848135aa04965e760b84c0df617379192cffe795a96a39552f2b8a69d09d098f45a0216674798b443ff8dd3ca344662a68f171c83964dc74b1054520e2f02b051c83c681255a34361d064e45c0e8389ac6f41c47d1582c6a04bc0e0741de5a40e48cbc1e808023dd13c8491a2a82c0b1abca98e407c83f62995426029c848b8e9b80a090983629708570914e0af4ac09010fa5e33f5c27a2541d62039a4dfc27d710125f32721f41d715ba64565e0137596d)))))))

private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000010000000008404000010000000000000000000001, 0x154410000055d5048000000000000000000000000000) :=
(br 150
(k 9 21 0x13212a197446471cc242ea9a088d589a54c4e2509c857a33094168513907cd2a1089cbb561aabc616d9040e52971e87c732d5c47a4213c3e56252d09082e23d1282f0a895c54c8d44951972e6b0d88d744a4a84a9e353a8ac2404150ae13323a9991c0dd18c140a3ec8233472e9d44a99530383ec11cc8372e07d82e212f02d5a95aac2e8c248549e4e015185e15069581f612b20e346559eb480417d180d4a025cc2f810b2503ec17824ca9a08f93881e8dcc9ad207d8954aa60b426645b9e4ce692bd1998e8b251b6d4a565199c56a55303ec055454c02a55e992a30a83eddc2dc330aa3589cc0c9a27a24a6a703ec1c941b10874020fcca8ea307d87e2a3d129984a07d8ce644c62835c49e3aa8cb42d2d40e4f16865dca316b14cc070ceea381fda3894c5048681ab263a9b580fb2d446e19b0681f2a50ca0861178645629048692a099f9939)
(br 142
(k 8 22 0x1481c5a5e2959f6a3296b51ca217f86512a2609c14743adcb6512c91eeb522394447d19e50e5120b391a398d51e2743b3a3ec87a905fea92328c3fb20ab451a9a52d8a20fb5300fb473a9cc0b01d424e07dd1813ec5e5307e83f2dd07ececd5747439d63c07b1e2f473b288dd76a35428e07a314e16a7a389c4d0eca660ed3421a3399d401d19469609d76935c0fb548cce44a398680a848ec729a01d1e0b090cce4813b0d047cd87faed07eb0b1c4a0303825ce640681a8639204bd349b05db87843258782403859391c66a303ec0266c178e7b990ce47338f85)
(br 138
(k 9 20 0x16e098ab0bb70fec3c7707b959c069591fa07f6d72841fa9a0d0f3040f608c6260683e1d636e1fdb3809ba085c6d70d4787185c0f421a8fc1498582116d08043c0f1199c238f6e8ee0f01b116a02118b4031e01e3c2411f35a48d083704021f3f5238c21796683f51e6b87f6e5394171ece2a50e160f0d5728c29c110a1544793580d0b0fe3c5605e94299f11d4d083f06a6a94567351142361f93c8c0d978fc9e3e2624c92458f3b519994a049dc19218ed2c3c9e14257190f3387d0f810386a3d468251ac4771f16e1a65098fe4c37ed6a04a7c260fdc1438783ec2bf7751e07e81607232a45a93339f41226cf2a9e523148cead3c824030bf090dcca3178a410f2a4dcccd2e9199861c5a5511ac4fd4d82dae79182ee8fa53cd361e8237f04ee28c0ecd499e5ad451e2d23ce6a3411983c1f6a65281ec51be5ba9a288196ecaebdb93607adc343ba7fd2e930cee8d63f26e87a3f0d331425600b58338a0fa7d6ea528ca92ab12c43c664f9a90a9071597fb5a67029dd62eba4dac07d8cf354c07d8ac07d94d764f03ca962ed27a841ab713e5ae662da328c1e194139)
(k 9 21 0x665f3e26895cc6115854e6290786a25392dc7e860bc848aca0b83e04058ac0fb332a83c6c03059049b0588c650d81cccab6e4d90416194387056350d5571c42491f8322a1201d3655058aedc8fb03ecec343b09842190a8483c059e81c109e81c5213770a83d6403fd0e974aed315caea3748a7609299741ea53f0cc567a9550c454c88cb7c72780bb77293c840b4ca182332d4b5266ad2c8adaeac1b2181b0b9642d32760e29264324b0b9c43c59084463f9928932860605d18af49149bcca2b8a404008583cb4019347e1646249c4cacb0b8f484258840f6f32121a0060f13634592c1a079da8c3d0aa9e0633908481d84d8d260d04818b41c0b4a83c05cc9c550182c0980cba9945278b6a6e6a300206c1c0649a10125d2480a859da4a54381d46660a5a55c10574053427990d03ee3c07d84b320b01659359da1d4a1a898127b8252c335a750302c9ae51be5260110e3b4cd2ac8ce531521e676ec9805cc29b3c78a60f00ba8b3464f6272a6dae5d134d62c92c0fb009944b4c84d4a7503b1017622f9f3992805ad9cd369a0fd1bf62d8c964522ca6d69262680cbad21fb1d9c3f0f03c175a1dc58de07d5934ea12236b402334788c3f1b0b636010701d8a8c01058420bad2663d46e62a6b406a3592785))))

private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000010000000008405000000000000000000000000001, 0x4154414000055d5048000010000000000000000000000) :=
(br 90
(k 9 23 0x42096f63a350e049af2c2e108fc4c13528172709b3d029a510f5b81293a3fdc2a5b9145729233f4c255468a8d62a8271433b9479786612856ac21131542455b141952899098a3e1eba63914f62bf0838963ea042a9d098154b0c8bcec0daa1b05e0b59499e41d818bddbc6b603fa9b489082a3ea219891439081c4c5b11d580bfd6c0cecdf0cab226870b64a0e0aaad0eba00c4f051fe6095560f1daca3ca34a4e139947e8f24cb25e09c4a627d6ed2dcd8813f9af5354a26a954463259241098809210f25a68dd64b9151247eb90a978b27b10c6c1efc3f18c0c812a9756d7e2951e2501d8946e4e4099546a154ed8afc13b90632545d894472ba0707d8b6096899e0b03ab83f9b511456e6905f72093483f5dc394a99c0fb8f164291aa248f6510207034b431747e2a97a3cec0fc5e4ff8ffe0f37c9566c16720595c4e17e862c24b3d9746a39094d1d2fd36690bcdc7d1624b37d8bcbf2a8a85c0cba0251f657234d156691382d34ae331d08a15058853ae12f09b2eba7234b44660fd1289d610a874ba0fb6d)
(br 74
(k 8 16 0x1f8dfe2523fc4c34819daac4b8cc840e2d81d883e898ed2a077e12d8c4a01dfa2c5c6388c5cde3f098133285c840ad444fb774a8181c477e120dc150909c2a260ecb24e5507e4e861789df815251792c7f62061e01806213483f417848a4588c85e6fb03042120317024d246018063d4316a5acb683303fc4a435d1f82e908b9bc2412c2a4d431d815646651b10665e0584fb3482c049087fbbab20484c4bb177d8184203f0b374fe9640c092f171c4ba3d2312b690e131b854768d02ac7591f946c43c3b89409d8add7a1eb64105c0fd0989406c104905b46c531983ca26d06c2fe4461b0917b6a085e1507812076c82f490ab683ddd66fe940fb)
(br 129
(k 8 16 0x90a924a60600cc4a65106c460b02aca869404a345c0511a88cc611c864dc2e9ca186cef1c9f4ba230cd0c4b0136ede87410723702ce97401ce88cfa5d43c79105eef393d9c48605a7584967e37a2868520a415de9d04a5889258683148994344e0a4e92c25845e04a242318e86454e8698e7b2f17e153127055385882b710e06a14d532048a0bcc41a0a098f0862685fa8a7b05869645bb2b6c1233713903f95312357e2902ca6391fb4a6898e872330e96427ed4e379528a187b538de54a28a0fb)
(br 131
(k 9 16 0x54ab560f19b3c0144a1653208acc5443444d1a55db07c1276058e4b20525c0a693a193e8fc721c85cde361991492aa19e16ee7d2e954362a0a9549d7d1c89d6b2a8dc68914502a9c962586c7207cfcb24b2afb9ac084210a7634aa2e87caa8a81650d14c395399a626786cd4a6160573c53aa84d97dc164aad14d5c944d497020aae4aa2ab294e5d1ac08ed141505c26154d12f3c4b8130431a525876230ec4c967d46a053594147401e0a351363b4e1633479893a118a8460f378ecbfd02f341564052a9ec5fd1c8c8194d09b0b1d47864c427fc64deb904db61b1ff93fab32a06a5b0785a6865721dcab9e11b2868fadb0255424a68992207644739edb155951bf0321e0500c96055b25caa1f158d40a0aa581b03390063e96cdc4a422d88496921eb20187eb6530141f958fea8b2396886a07229b620d98a16690cc464e8645a7b2491403cf1ac2c344a722e8525d0186ec5020d855658ffc64ba231506d14176787d6292b208a71191686832b21b0342d04155c60b34a6c6f9594d03f44a331d6d)
(br 141
(k 8 16 0x123966f1d8296f14c4247db2bbe47fe488fc6f35a88210d5f8623a16c22981d688340f6490a8b28a397ee01805590680ac6426f299e8910f85cde1a1d5d0ec61028b80363ac86462de2e80c0b158145cdf4ab63ea2c1941fe3765a1a740c068c82c72c73e81e6da513ae94c0ba0ac71aac94c9c2111a751e1e8a2ca171aab207d9b8062303edbc7fe1b2206a1a3ba51394c27472460d1a4ce6a16063aaa0156e3a03a4fb2715afc2fdb68f56436cc5563a5103a62c12fc957a4e2b07a6ab8328e83c36063d0744a3d0783abab209c3c6e633681d1193861688eb7c52a2cf33db41e060b37e425306759776d129ea68993a4e81f776711b4712103ec36864e83a6d284c21e352b96c5c07a956cecaa1b0315)
(br 142
(k 8 15 0x9b29965b62689a4e4fb28b3c02e4ff05939459f4a6d29dc83f4799fe62478c2173f14d2cca9a7619f2cd68a3d34da1f89454aa722d9bc1e390847230e78c51e4a2fd844ff13b284aaa4e8d4da3f3284a5351a5130276150c48361a0688594174b09ba73100a8d23e4c4363b0a26233650d1f80d051fa9cd42c251da54ce0519c612299cb6629a02854363c156dd9a4a22a04fc0588d35c66a00d9b4d19e8c79b4e40428623a565535d)
(br 143
(k 4 10 0x3f36944ae0db90429a4103ecec265303)
(br 146
(k 9 21 0x6c83c1fdae4b99350a8842b930854288c8d40a155d1741e1f5f8611d817d9435d10c0c5d9b2109ff0b8dc0c7605494d00c3d01b2803650b9399e2bbe006627155408ba0a5c814761b496f06a27308ac0cb41b0a82a27610844b309387b0215430ac7a5b8e06436371d81536615d45590f5273285c1f8b8f9d6cf32919b487198dae81e15488323699e2a8159159b81858051192d4e1b0b24e1b431a82b1f48884363337f88a1149d451fe0d4864527678af841b6d5d10227610d8409bfdc2b26e46dc818b29d00d029210a2b2803650aa04dafad6185744b81843cf0d944da10ae83c6407cb96aa8ba2e8f4dc761b15174140f86d123f259ac05b68c2194d3703814111419254688d23fc4a2a06019e8469bd15c219333483c6c8d3488c06256d0910b998d57406ca06c370c9865c489f88ce31583c36926d35378940e04e43325634da1b0dab72b0307d82b1b9bc1f61711846ca1b0a89c1c8573c361a8ae043227038f)
(k 8 16 0xa8b2094c7561f89ad9087cbf299ee1f318d2190a94ced6c5fd04a264303f6bf210aac82ebd43e8a540ca721c7c308e4842e0ace62c4a4b5b0ac7e488944c6e0585430908d49d3e9b84c613b5907642155b10c6a0b3f0fc6a1539b110416350e46ab37e061e0a8353912c8215591f8940db42e50ecb272e50e49098d827251bc0b3c0c81678956e468424312a9eac21050163c9d741178d8a4a1283c06961b6261e2501ae4fd442598c610c9f8018789a8988130da1cdb10b186a21650303c063b185564a11b293832e12a8f6e477f8140361015242a96b2374635926ee51e06736202a35035904e1508d7567740fd12b686313524da1502ab23f28904c5da8f03bfa5)))))))))

private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000010400000008404000000000000000000000000001, 0x154410000055d5049000010000000000000000000000) :=
(br 152
(k 6 19 0x1e42e9f4166d69ac4f951a9cad1e5bc5aa70ba8d4427a8daca3412b00a146e8e26e9c662b1bac63c4a0d)
(br 104
(k 8 16 0x12983cc2af3287c0f0f8c85e3f2595e710311dca2581a78043f38896060d00b0b583e7111f2910cb641fa234f2d151d6a999d0400d446e00f06a418505c4611f690dc26a317536d1ac026608e3eca0fca66b031048aa14703ec4a466238a16d84a8c091add818cdb4490a95ca12da9c3ee1209840ebc2c14282274f538d54c29049b42c4751998346c20a389c163306416b71e024057107e94d4603f4012f51858d24d3b8cc6f951a888253d119d2c6a5189aa3470c8a26954806b60106b593804816842c287ac2d0402125049a332294d9c011ba8c82a96b6d13fa5b8f2d)
(br 96
(k 8 16 0x1b1280c03010bc068228ca4c20df2459b3382c9493773946aa3468dc0ea63a1d81401bf5383a2ea50046ce50763a539fa6d094a3b0341cb40703f68a4f0b806268f93ec038d0fcae090261727da441c05a41f0188d2d0f8644c03038e8095181d0bb83b2a0bafc570eed6b65d86bde14b8e8b3a993832e08e9269a2f31896b5028860715c7e1b2d4880b48a5135a59c0d80f9016968a94ee821d530bd3e09f63a9f2b9495ac2608bd7aee5329cced2160e8032d3043ff2280b485a9319ce20149d09ac32166e169940a4a84c453b0534a37dd01c07fabca4c3a22ed9c161b8a57b4207cc68e99a388e0080c0fb382ddc5d535bb1)
(br 174
(k 8 15 0x2cd629e289e3d2709a5e3f519b4632d81e2a5688f471abf5351016250f0dc4b23520499c13bcbbc64ea0421ea3853ab356c3f0247eeea3126324d1b8781ea3178dc942c0cd716c52715fa68dc71b88d47ea32703695f62904e085f1aa35ff1a896d4c7c6d098baab5b1b01e53790584a3705b3838e3a4c32670b3594db40ca542db2933394c6d018bc96ec2f5f944daca29a550a470701)
(br 90
(k 7 13 0x13e148647e8207ee12919824bc069a28efcce0f28c3a424e6c825c62f078d103f5052add0bcca3b0c859b807178dda41d9041fad16e9ac061e9a104ddb2a72687e66da0593808032d1082c8d13ec9c3603d8a0b790124c793395c09a18240ab6a52ff8021b6da925)
(br 78
(k 8 16 0x2fa3258966a178f50ccea708ee20483c455d432129db269219b434a896cdbba1cad2a2a12d89e8c0c272d8d94ea320b5d26d92299c11c3d34cea32719d52416d2d0d217a9109b81be416a84df2213ba893a68dc6da88eea9270db6a8c039fad85860b09e41f90f03f2d20194c164e6d0a5470fdd1983f178d41f9305e60181ea4dfa160f6e80489fe067d0b238cdb4dc0449d487e57a9d2606212751d680e6500c1e5aa30d)
(br 112
(k 7 13 0x7793cb4521914e165309a57250bf6160f190304a3f0b0ce4a0b1902c3235c2c32f2e20e14ce3ae0dc959c8233094070b84ff6d819b82e02e3a9c070483745e1a137c85b688257388413c93ed1a35389b82609318121302ea7954d2919ceca90bf969548ec2e0a9d5383245352f0b1ae16dd5347)
(k 9 21 0x1d2d9d5ca6289fa38bc93a051d5428a0a98caa7500ae24b1fd6b085e09148dfd71259143c908a68d0c050dceb46672d410942e1d09794cd6702ebf52a8c74afae4e0d51a0b8ee944dcaa8cced2331d010a18d407461c4120655824846af22d66f2a8842028b8742f0391476054f3445e79468c296861771a4543a316a0a3a98d2018423f719683e27cd4d094279234427949d681fa820180ae32d4d90534ad0d27919978e83c6331dbfe5fca08205a4bc7466cda353a993e0b884dc36a91c40a07f5824da1071433fea6cea066e8485e1e4f43f25a3a374bc120a8bcd427f98c6a2f048dd1fe85fca775cea82e218cdf6c0c43518fce2420a9360623908b9c6411068cb427f866e29f1b536d00a5ff53a6ca6519dca627c8e8bfa1dd1cda0ecfc132601b5c2ea71f82e9a473cc77463ad21a8fd560951ab93857f784a3f0e839d41204878ce0f4e94f75356c793a82406014125e3f215185a21170631f8181d44c0c3c9b1fd39562e1d690fc12ee9a018062e1d6d5193a88061dd399c1e1a51827cb7c420f3494d3544799ac9df858210841505ba0b07ca94093d1a213182c0c8d318b9b86c4d3313e06210d8375293250062da149857294af1aa94fb4504213147d441849bcaa3ba028b58a6f9534706861388f3521fd93d6cae2883cce57094ceb6a62d8e20fa10250380ca69b4212ebd399c8e930b2719))))))))

private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000010100000008404000000000000000000000000001, 0x154414000055d5049000010000000000000000000000) :=
(br 96
(k 7 16 0xf60303e44a358630e8b44c02159ec024ff2adb9370e0e8de4c9b08d2a2bb701c465d88b079b9512b220d2b871b9c8876901a9c071a9bc0245408155d4c2b868c6d918cca55390a5922b5cbb95cb91de4deedcccc953a2c3f07c8aa2b5a88a3d8aeed4e8d07cdc857e8fef4569518c7e955c8edeccc0735a9d88879115c5a414da988a492b93d46536e8fccc6b2b9f47)
(k 9 21 0x1ba7c4f83e46e9dc3de4ad9a1479a799f01d028d1534f3e519993e407b28c6424382e0f919e68b4210f8b5c63f51b58051598cfa8a981a375187f627c1f243d19ad5a37c50b919817966d42a33594ed177816b5447712bae33cddd3906086bb93a3f07caf41ead3901fa07c862a2ad31c7eae0f18e7711fe130bb183e546e30d83e1c5d1d0b5024322ab4720f147aecd0482cfa982da3568341ed609ff31b086317072b41431a740ae256a66b1bb65e4453586f612281faad07cc9a08a6250949f2950572150a98cc569531042a7cac50019ec6b5a2d00c8aa79b9f068cc94031694e07cde7d746a1b536b0c612c2aba0323cfa8c36e26b0248e1b3ba8caa860d9541b2a9596982c95685d85049f012c807c8d4021aa35f982bf03e5dc4a04a8c373ba8c07c86a0b75a463ad4de389a6b41f22b12a8850caaac0e250d5199882259f2c82b0d1dc660d711288e6a5927655ace5b4031580a2b9f0cc053583c1fd383c854c091f856cff14dbc042b019ee8c17f6a3a7313c83eb40f37471744a7b1580c150286f0914a9c6b3e011991c0fa8d1c0e011b8954d2ad6596d07e5307af45fb25522535e8bf782a31ba38de33129adb4b273622ba7ca36ba3ecd2054aa61312501b2a253903f13048dd4c34eb8d46672baea3cb153e5715526b92e4dec4666d2e4aa0aa7d740e2ffc1ba34a3e69f51d8962514f9241c66da4a0792a330ab2b46256d0b90283d7b62d719b77451ce451519dc9fbf9b2546ead4185))

private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000010000000008404400000000000000000000000001, 0x154415000055d5049000010000000000000000000000) :=
(br 90
(k 7 17 0xdabfc7ad6285f6bb590e91cbc9d031ed2e4d8841de118dec7b97032393807ad5c99c27394b2235fd6972cea25b251140387efddc237cb5c08d0d4e450bec8ebb169780ee53672410bfe39018aad117ec33148e8729b414715c529a278f)
(br 96
(k 8 17 0x4f2e5942d03b882cb90589eca2e168d816b51986c522fd0b4363527b3536b905919c83da7adc9ab55280ad96729b48faee158da0a38469f3b866770ddeae6c44e3d9c45ff0f45ff058e6fd6c2f53a6c0e03066af328bf40e7a2d46c162344948ee9500c827a87570e13787d9c725a8540e7a1ad088ba32a239bcca00c3e390b3d774d1394a0b08fbb94a9b83b7b20ab97ea501fb9519492297757e80a3b6f1bcbf775711a689c1b13a1cb6671a751d)
(br 92
(k 8 18 0x1146a5e6c99d9b76af0fa8b2740eee1b416ea54350b00ca456a082c6a46058a25a05945436a5dc08aee4770d99c6a4a9dc1c35814da98e32296f9abb0ffeef3395a6c2ca207e5362b1c48f95ba668e2501dbac56b815a79b01243f36ed9e13390d365c80c478e4d8eeb8598add05fb82dd3a4558928af5c2da29e5695b729b5909e45e11a874f6432d05bae56f688c4f0b2742938f08aa2ded9501515956575dca9b53416d)
(k 9 19 0x12a793aa985734e080a35cca27f81784dc56a6d35a494db0d426f2713a80a5ea616814a6661683858791d198940307f6b72529806f20181ca63314c660adb1d0b0050b02d4c6d858cee78c3ed6a20a9540e6702c3a75370161d2899f049aee00c5e16752ab492e752d054aa0a81dfa091a375f824aeb70197abff590b49fd33d1a9f2b85ad20182409694fe8599c4920871350282ed216b25696407e96492b76902c6a2d0fa9841030fb3a88ae37b907cccac189c40e989ad5aa29b0d8169c53af23a6b069653c94a12b02f8204ae564255c9a42626a9576af1501221a2764aa537913f1c5c9d38ae5eef63a02a6a4f313a8268d5a572623a5314c527510875444d0a9a4a6db7e2c868581605969ec25e52fc5a028b4569705a3ffafe71c2d646ba10151a3a198754c1c9c0bf4140e367843fd0d51ad90b4c71c27dbd88418ab485b24e468b46601eb4c54c521633857138de432116f28754d441bc24aa2d13c638eef00d22ee160c42c36ef2582e2b1886d696f05aa2c78e01faee3e84d8c372e675341106851c1b1ac122352e4f03028240901dd8a42c1525b902c12872b5db7a04a9e295392c574a57b936939d631070524f0b12813c2c569b5398b140c9c030db6bb813278eaaf1a9dc2d36063329827b05ad7e6700f8c943e594a8aca67299b681080e95ac2f31d3c6a59003149af1b38594c12f199dca88a6590480c5602436535d80a090d94979760616b610c3ea60347b1))))

private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000010000000008404100000000000000000000000001, 0x154415000055d5049400010000000000000000000000) :=
(br 178
(k 8 18 0x28688c0436ba030a4360308206f2a60565429002198d14ca869166302b2a1a018bd64dc2c85bb4d4e4ef19a6c43a6b06443307b046f524a81a2e8bca68b14cad58170e0161a6269064929a7646b04c66937013746ac7298cfb568dc3729c5835ac0105a032e9d1a86d169ad088aa16b0b39014d64fd0c60b0a41e8b97298bc9676004461a11abf449079d8289a20436a6ac030bcc60d39374107d1f01804321a5303c329b268d4e5451c0ec0c361ebf198288e5ac02470f0e40b1c91caf2a51bd19a68119f4528e0b83621c32a721242c1b3e876170da79246b45391db5a828e5b8f)
(br 96
(k 7 16 0xb0ccf69e1b0b437520b46c01a2eed6a330da782d7aa4467721bc73440e922c45a9e3523394714201af4d2ce0b5b0522339474d136fc2fd8079124a346e153788d343475aec8a05394b4ee06d3c0ab51a48ce51cb6bf41)
(br 150
(k 9 20 0xd06e0fd0a42fb19868198358c353dc70f5ecb11be47b2e62160ae370b0c88a530ca38661a62e576b3812331489c1a47052093086ce11f8b8594c0903954d254660294d342938a2d1dac03f417a9914d26e2e8378237330b1a49c321752a161aa99ad34066373127ec12050dea40216194f249351e84191caa6331ac1f9014d00171e55686ee0a98cc00d4c67ca014d56b58651c1a024c6062f2a4662e23384d695c104e2d533d866270280b8d340240662021a16a20365ed6278580c94fd5354422e54c69a922882c0b1505f8eaf0ca48a20b4f0d3902d318187c0200cb4c201825a5354c37fa6c095ba986eb7f52b8533b41fa31c10e4dea51c2960a94e10c86d3b2a1a15c4fbc11b8ae37a90a66114c0376123f179aa178a5c28b13ed1a0fd02406d29a5480fd3747069885a08b76d81403a90b254366f28b495c0295c0216a91502c391f2fcd22e8f8346c2f068ba486e269a40900b085e1b0185f65a1619410dcae04a4dcac833e50ce9409a98cd341ab842ca61242d1c299a42c66a93726d080db8814d6a6017842d04254ae9a410b5979)
(br 158
(k 6 13 0x634d03166e516006926907ae5659a79298b2532c4b25300bb82fb28aad0e3483c24ca9a1984601510d0b03433ae4e41)
(br 174
(k 8 16 0x2bc0c36d107e092724d481311b342dba335103d721ea4ac8122f4698c04493298c3c9bf69b0f29a8a38512d80c01b1a2ebc0b1391c722b8ec0daaca0186c152e9391d2c15290f21d560586c3c7255a38eccc61468062f0d8e42c523591a0f012ba440a5147954d0c6035c8052f31c680857e88c32b939ad0023084847c9578a44c29059c878cc29459444897e42a3f2b8043e553424aa564708643c66a2270dd5cd498808b20123817732b4b82329ba1f511c85fe018271304b184f962e4bcc64b8dc11ac737a4a944cc631c80300938e6f4059c99857e9391d4457d857daacc43f6b271cada68b2290247e2bec06b95b1247faa1faac6c9c333c82e5695dc5c9f522d5064e51cb65937)
(k 9 19 0x123f3185c6631a3404b2025023f0198965dc018067e0f13154963f07d58d276078cc2f161f865a255094d00623e500355310ef0d819887ac8169641e624f091d8cc64539bcccca070029a06161a3741f9973d89e2925c352d14f0aec03f4b40ebb279efac2d1abad778e2282f4485f764553eccb92e717b3ac8a17dda5f1cc42c3d8b4d48a03f4356c814920fc81fa621605f662609387f6e55314d4a29824893b4d1b670a63e9d03ad45d99c2c24538b308cee2d605976a614c2c4e07e8df1c1e4579244a5a90092a270089faf23b89c644dc3a544e43ab46ed7722594b5217cd9986e8ca2b459c4537446074f308144513a1b4f7fc85ab570e3bbcbc4f8b014244f0069e4645578a45a6a174214dc4c27b168a44d0928b4d56835bf6d66393c1f41f9d750a781b8e0e295d859c8098243f29b3e8b731269e4045a07e536011f0f0062300bc8659c03f4f253b39f46ac64b178240135a1c00a6cc55a33c109d343113f4d65a46a626c661a2994936463e8454d0d01c247d03a4b59ca880f1bb8891eb5d81f5a9559cff66b7682984837acec0f0ffeaf533ccb968120fcb88a9b4eb8576dfb1bfc00c8c2436871da2d4c6e9e0d83ff83d4d6a1b2d3392e327b4b0fa0717a2c6506a88d253458b814a98091968284b8c92cb40c8630e06f696ab4d603f5343f6401a04ee4d00ce87d2213012ae913e8a516e2409f5164580a9b08534d5b865de1a4bfee233e4bfd0ccb852228665c45710d0bafa45d6834dce42ff80e1a79188533fdabc1fa18b8487530241b8fd63bfc3fd56815c6d931f5c053083f47376452b4eb0def0b4147))))))

private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000010040000008404000000000000000000000000001, 0x154415000055d5049500010000000000000000000000) :=
(br 92
(k 9 17 0x149e06d7452090840c340ff4849e3303c5828be86d161704a6a48470197583ba3fe4dc7d3302bba339acdfa5d090b20319048b434493589f8a084df2593385c5b88610c819756213c828e20ba8b4bcd756820eb865375a8e20ba80083855cbafbae20d8b4d63a8b4c32e239d46637718b531378a452ac3e8255e9e49086122f15750b3642ffa4c661a5300b95ac29048bc8a210d80ce121fa67cabc0f5abb0b852506c060701aa2074906c0e3b8340dc43aa7c1a1621252b421eb8dfaea2553bf16219629ad4416314bc070a144bc12b22794c509c5c68521279642cdc4b722e40c3e1c4c26b03012e833eb8651d429f3aa9886671641ad65f8942cba2a3598cea29129743f229ae41a5d12a49a8b916aa94c474281502331d54dba5e35d5a53472c9d4d403251d)
(br 72
(k 8 21 0x280d1f97fa8618a5d6409458fcb464d60dc0fda9234028688cdc030c9ec3a0533b642abae1310c21f8becde14314b9c217db391fac505765642c1b819dc05cc29d33aa85424c64b0dc1c25cdd54c65e0b89f60187cbac125c691a2a774d317293600f046f5a528172f374dd4ba857d299c246e0bc2caa5d210d89625fb8e8131080eaf188fc2cc74aee00e94ba1ba97900e5d179d4dc0185c120737a926cf9928d318bc33ab8bf040b00ca3821718d4a3837610ca26231baa8541bce886aa3195414bc030d8dc9f0d946a45500bbaedf851630da049a4d82c5d2787c630e86c1c47c86e04c4bc3c8586d3e521bba8bb7e119bcba4e83811a6d0d34ea5e8b556953)
(br 100
(k 9 22 0x3242e3ff4e952c23385d5694d2de156781880ff4e8d5d57e4ea2690ae58aeca528f2379542a8ff7d40ff31ba935444d4aab89a2698df898790b6280b3298c4a059c4d69a673101549b86e27114aa0b1b80dc8ad3582c0b7968d09921758adcd2a515416ab51750de12ab0b80d34bc1f80aa43726b3c4c189557e0203512845e790c41603750c4068d0a9e40955baa3ec0369231357e36ba16954955d08a0500caa6802138489fa9b1785f5a018bce29a1602743f722818bc1633095a42f199bba821715081536e1268e3ae049d409099d43671ad09a124e16f23a004c60a0b99da21792c74dc1792c75a412809984a03289e43a2609c9d010e9893af203a23148498c5e6279050f29d6292c75a2284c4ce3f12809b80319c09148b8098944f21d13a5072c4525704229468191a3ab1a500a1a825bc75a43044c0daa1dcb26c3600a68b98c0387d725e4b31998389080c021f0c8b59c38908d5e4332e8d402673cb5a8a38038bf206173713e44a34895ac47d86cd22502a5e170386ea6848e00c54ae070b43e0a048b6ad4401814521ff4054ee38a41cc48ebf019f)
(br 98
(k 7 15 0x30544570d4580601abc5a31a105c7a3ad2179ec360d80c236da5c069b3142c989c2d08c2a058c5c5b60607ee21393fd0a1503135105e93310aa0309178142c018bfb418cd8585e03f369154550a979b8e92a542798a4cce9d0c526614e99c8152ac49a8513030112e1301a76b398a15446e1d0133)
(br 82
(k 7 14 0x1160d210388c244f0aae81e9a5374a123a0c8464215033755a17f84235bd1303662278846a19dba219d0ca146edb09032c40a515bb6c37bd5fa04bee53e065342a2681f2014246a02d883695822e82e1a8b60ca8dcc42d1ab584d06939c5b63298c4f01fe2a123092a9a266b0312e01486cea21a1b4581a460859c461b095d02ac7278489ac60e16084921229b901)
(br 78
(k 8 13 0xb9428d51213031122f4ec99081303108b8019dc9c6621932d00621933bab42101d2806099f00c340d508dd485e0d118bfe9b0da4cdb019c60f5a466254d025562ba6bc846170840c349c018661fd60f1dca891c2c0392ae4185d70a3d252eae64c8e0243fa0fc8fc6e8ffa6e33a10146a9a149940a8e1602a6e3f314a806070292cf89d072e8d4061aae5da37f83f207e42c674a476701)
(br 84
(br 148
(k 7 13 0x2e0113ac41b0085c66199ea3afc528515c2ab1c8e9b42b8a78842789e758edb239621d85090425758a3b284e7e061f9240a0858c120311a38118b466c1e34298a883371168d42fc8291a230dcd51cb7851d2f)
(br 138
(k 7 12 0x316b91fa019b86a6314d39c24917970f5051a86974d7e1c70aa42632ebd8450e85cdc10a9caae2976fe952ba0290c1255e1a122442dd0e21a6314a84145da71c5763f3501c861ab881a635d31670fce14f5d83b8e25c12054285f66eb1930066ea9a161)
(k 9 21 0x6b4ac4254981a4d310b825090288f93df588c091f9c71d2609c15120f4522f2e7bbd9883974354481307069765d4e361f94e62069944a07ea4caf923f48a212c4fe5c3f3d8f60d2b93674421207fe257113fcca12a68a73149c289818a71a8181c3dc24262682bb91f6026eea702a6f9938360911815759c0402a17d9891fa01434423f67015d2acbc274989721850303f2016080a3d07f4024a9b34a54ad348d4ba23128ee25014d064a933f998e7b10928351e93cba0531011a4e331930d0951062c7095590a0d3871cbaa70153d092e9b80671af45d018698821032e926466f52024dc0a01c0a150914f09280cf804d29343f568cd0b26a225790cd3e370640aa91bfc2d10cff083fa1086c075a4d06e4952cf8cc9d2a877374a818f79f459341dbfa528cd528b4f8dc12ba02486f74f0282a6bc2020ee6fd51084213d01d2864690c8941283faa203f4a2a901a5f3270461b0117826aa464c2351e9389e350044e6e98886a5c42410914b4510104a421719c4603e69b054a80609028ccdc340518abc6a03abf149a1750c6a031a466254d2779a101c66a10969d123489414259b4a84ea6c2645108b40c0a4a33370036900eeab52a6a0842426048941416a9c0a4a6e538966c031fcaa682183f2073a89028348282eee123f1280c1701a684c9de446a4c626e331a55233278500c124f7b88c054d13d4ede1b015d63526b8486ad792f1d)))
(k 7 12 0x38818a202d6d086d36379555605198684203791e4e21fd85a629a0188c2ff9f2dd5a770d9a4099f00c0e0191877672d51850e93e0380c216ca9f14c40323dc80a02a28423f432946e21b9128c5471f8943f238396b39da1301a7131513300e4ab900d72332ec991cb9d18501))))))))

private theorem closed1_10 : ClosedState 0 238 (0x200000000000000040010000000008404000000000000000000000000001, 0x154415400055d5049500010000000000000000000000) :=
(br 92
(k 8 17 0x1a2219aeb6ec10ceb6a087d47e166b02a69dca43202d650a32a7cd1ad056bcea9a7703154a2815381407f5360badbb01b10836d527c85b940b5a320fcdf29333aec46023758b5aa6718fc1f0d87fba914d1d94ccd1c05979aa910c86c06230233bd297c68ed1c2985b93449168a16ec327514b0b723d07c66459165e812a824851a3d17716331d87e7d00ae49ff228e08e425e0791e34a76511add1a99d368e4d688c818a5851e919b8a2f32505f6a5198942f4fd6e5218c7e1f94da93ccc4fb3c6ab9b50291a39d63c3180c04463307)
(br 96
(k 8 19 0x26bf0307e5c82cf45e136681a39d53e07fe8e25428ce85178546ebf075c8634726e48cc270a82f319bd1cc22509d34644711d35940e062691c67aa188cc064baf4c68e460950a120cdc8ec46e481c5e2a04e17e8a8dd7e1247d50dc5c8cc9d7e9e3f12a142a474a9f3cdd40417f7641fe43eee0307c062febccc535da0c4ce4a33853a85699c0e147b72b60128eb9291287cea11d6a623459c64273313c860e9f3a80806b9059d4073aaac5ac2dcf0ad8330bf50a8e9f129d44b03872988c8cc0f1a755b7b1b)
(br 100
(k 8 16 0x935a3b6d4e053a804a3e0a957e2399895722380a130f03c5e4abf09ccc479f5cc8a88f235278289899afc07ec9e0e05f6627951a51750fb750643c9c2fb94f8218d48ace6b3c972092f09cecc51c043d03e34eadd1b8d10f4db343ea399d3e2942fb6701315682ceaa23e043828e09f4a75251751f654a382f0a98dc812165c998dc04189d44d129087d740eb9004b9a50bd26668ea24615266268cd580a421f0ec260e1a2792f4d0f5cad82f0982431049acf21e33473a81383c2fb9703c669d7901e5f4e23b39881e4a1eba8082607079d56c8db91b)
(br 148
(k 8 16 0xc1364e062f4098565ac32108c2dedb0a971192f17fe1431f641487cefb237ad0cac8dbad6683ee1019ecc78cf510df8c22906430a7b1c926202866b5643118452062ffc28212337090bd0a7e160d66221c50587a660a82a063d23102090b0789464041781e609d8232f8d31032621943261036a8599d0a6e028e0bcc2091b8521fdb159abf052623709590b06e123f2886109865bc5245254d84217d8bfe590261203228540a4a5f0a470dc4a0581e932fc2cbe143b03e51a017c632853747084de24c946e0b856501f3)
(br 138
(k 7 12 0x3f018cc6a0c836568c87c6114884fcc43c6e06cbc062329c3b469821d90a3764c6a421916bb79b7614c4015edde973580ab54b865e4c64c3c0f08c2fd11918d2e6a059de9c108c8760f6b08a3223359aeeb387e3b0481cee22c64760791064ca2fd53701)
(br 144
(k 9 20 0x219546311afd4e4249009282892df98c1e161b17ebd10d2e1e169b0046f14954246fada1cec4f108044c940c35a24263b08c158c0101dda9c1c133d574099f8215792c7e13c93d8197eab5d5b00c02018554e7605c10c615032e90cc90a8ba4fb0089815577a058142a2740ace7b0aa29e8964e9f854bf2d863670a81908483e29c6b5e6513a423f0ed6d2c0c3c630982636bf1945b098190a1c5d0d80cbd6501206108c4f46403290b2fcce6e8950e3212af594bf0f012443185576ac931aee01fb87010fa44365b17a021fab1223f01070043ccd342e80c019bcba4909590fc9f2c13100c3c660548c7a0702a96275bc929e37b08187a3611abc4f4de392e6b18a6f7e1c942754e05251e8ccd512aa476b5198f594c41183eac0a09274a907d5814030931bb0155fb341494ce5907010120e1f10833838085216b61e8d93a42a58184a1981c061dde94528196cb2338716504f151637c8ef02b392f98081212bad74451dad867569284a23095906436230955a128b9b0b75)
(k 8 17 0xd13300d94c402b74c5a326108fcb24f0fcaa36145eea51900995740a954242ec0864ec0d944644c0c9536054438dd2e0430a5a7536b2060a8d814314282a2549dd80b58323ea4c3ff459340938948b293c55b29cf37b8c843594b82ea833db04aed741763109d6a5c1484a73f278123f3eae8f8b22129d2e6d982774a320df6c0be949a57593b6524c1959af030fd5e32d3a25e42195259a5498c836d6694640c6c2c0cc0602622925b4536670c44a871d7360192ac8875fda6c1f3850fc61917f736bf51931b85ba818b76d43202ad4d80fd855ea166da1c2a02ba4492c259d5381d9bceab21601190307c4a15018121c7b64d5fd8bd5a25056b06a022585519f)))))))

private theorem closed1_11 : ClosedState 0 238 (0x200000000000000000010000000008404001000000000000000000000001, 0x554415400055d5049500010000000000000000000000) :=
(br 98
(k 6 12 0xcf4d86c06d2028dd242a0b452732a570a45a160d84615393305a8aa1005da175140acecd3ce6c150287684940c45ff5ba10e859b216d0cd90e82d584ca90b3327)
(br 90
(k 7 15 0x86c8086cc43f0ab38cf72b60fc4fd16b382efaecae4057f4a5cadc0fc8dc04660181c524daa46722528cd24c152a546629bd0cd0ed92fd9ca380089826451fb44666b9101574130308c062ab69a2baf41b7726c6ea9394117e0a374dae4524d829086018d2f26cde5534e4663a52a5552339f)
(br 178
(k 7 13 0x1740d8055f67d17a042e86ccc4ff03a2c895c13fc6c5e6540a48df1ba54232fd9c8a9b282153425a5aa04457a9489217279d9c48d03a9d4c04875a82433711b2b5042900b0bdbb28fc174917fa414ac883836238d0020e955d8a60416a4e84170288c7e4fcd333947)
(br 142
(k 9 16 0xab1f814120fc9f609187357e0612a1cf413c96ac0a660483806bf1e817e9e8ec670e07652e413ff2c0ff4aa442f5c9743617bdc6e080ff0fc3603fc4ca5723d328ca07fb251205b09dd28235c9845c194f5022fa9cb09e5e7d0f61717ae6a59634272e48ad102d4ea47204e165330d4ae51a67a53b870ee52275c8ee093d2e4ec9b5a88f90994e7b07e85b4482025dd725c9db386702a5412439885ae6a7057a1f84c763d335700c04a94bc07720b42d36a54a8dd3d68ad4d161331c9d9721692cec0e1d95d722f338d374712cee07e172a7706a5e0ace5b5e8050a81cc90385ca9b88c65608ee3d018ec234bc2caf82ce375ea388a070bc1744d94d982d7370d9b22281e6ddc21858d5366ce8b34a577473921c613b09a9c6e451bfe08e1c179a3d09818bc9b05254d01c372fd80e1501e4402ab01e040103c68dce4812eaac7605250d)
(br 158
(k 6 12 0x8e40e504142a01a4e7922ca0ab941c2fea94653783603874aaf466248322a66a780a66021a006353890d9c651e99a55341ba24eb9)
(br 182
(k 6 12 0x3b8180e091f969c2431f8d8ba3303b3404379daac261704cba1f0193ec460985c632a9f6442b1a13e43e661687c0104c1c3e0377d14d27)
(br 146
(k 9 21 0xe13788c9c05006529116a285a9202a106c0e489180c4928402ca00c06344493c0c0ed511e5c380601bbc2aceae0546c5a490182e67558ec0a029a4a0d836090fb480c0b407b237310bec65cd471bc32f5ae8ca0601463da85c12034493fd41a50c5fa366271470ca8aa70d85d8e23235022924446d25e4aa4c0c67149b20fcb4a3a684d0fcb5c6393cc2a547128becaf923f45267cd0109a3719018e22d6e99aab04804f61681c3e235ac393a785a0b8dea4060106201274f24e39521f0088c56842c0d87d0d6a248462a2e8f8582e6105d0c0a02c8824829942f222302f56369a20524bc04cd008370e57a91247d67b84495d01239b99813d94c54a0ca94dd52670114216672d09fecf22aa40ee4a5244060050e554a474d4113c82ed66827fdbd281605c9c38dca5248dccccd2d61c0b4f24a9491249983e40301c0638da8d5026102803d393fce20532a2906444af095e862a19574064711c0ab52d494d39)
(k 9 20 0xb902cdc139e84d9b0e248647e12d5e55691bdc89ff1fb3d081a8c8a45fa5ca9c5eca37c8caed2e44e6a2f3084d691a604aa61a7131a40ebd197ac155a57a52b92f4cf760777d84e65a9cd09ed1193599c0e097104caa2743f58e095c9bcb74581c12a72f2e4cac65c8bc03b494d34ee44b901d6a5e7d08669130494ea82f378c99465271bc5e764d0bc3f29a6c58a6522e025db64161a8b85e2925caab917899c42f911551629138b8bd631799c5309c5ca7346514d342e7602194269e19a48fc1aa79247f52058aace07425a1a6840594c8635539385ea76508626cd0529c4d2f71010156a0281c523b05205cd3887ec0448b485202de2447ed2245a57a02c65a319991852168321f93cb4058ca14b4582614a5d4e2d0112ca900a48038f422fd21c9a671f82c4943d4805c46c5c8ec0d161b2e4061b910520e27f98406148870b52b2c09f829d901dc416168a45fa05c71022306dc49fe0b0d667db74e22fd85a95953c1ddc80b71038149e46528d9223f52a2998faa5016aa0702968cd24e407e8aeed1bfd425a930a46407c93f423fc0a023961c814d17a94642fe86e6d4c0fa1b1183e45f736a93941))))))))

private theorem closed1_12 : ClosedState 0 238 (0x200000000000000000010000040008404000000000000000000000000001, 0x554415400055d5049501110001000000000000000000) :=
(br 100
(k 9 22 0x190f064463083f14c61c319f0141f5a0bc2fb3c85815a4d90b4313fe85887538bc0917d291fa16d13584f903f44e27915ac3c13149163f81699704d056971810c245e0a1e02b4b5e388b1a4e2e107eb775d84179881fa187642fec52770522e042da73417539ac1880a3547f8ba9c2c930f0ec8b1fec90e4e07ed4bc8072d3bce26a433144e29032b71093f984d37e84e4aa6828e21b2ea284e717903e085207064fca7038658c031485f66b4a693167010c952819f8f42e3310eab0f0265d0c85d56051087c3c7a3303b880987819ab18076b21a58310135827e519db9022787b9042090fa343c0603c4d7257da741fab048fd8df427cb049a69064f207349781a93e09a4fa7a168bccc8c31395e4adcd24d36e56b04c0e097729510bf2b931cf2263ca9c1d5a469e452218105d963b090a45e09139a8c15282404e2988281c4ece1a4a246b73b9984f38bcae412074b1d)
(br 112
(br 78
(k 6 12 0x149e629f02f431a82a141fa6b0a071443988dee40b9095c12491ec06619d448fc031fa788a3f09d3cc26a160e2cd2101d2409c70567)
(br 70
(k 6 12 0x9211344249173381b9f05f022729a71c6ebc73c99c1d1098e9d6a3f4e9687e1d75884e2c21843442cb0690f86cb9d80cd916d384b986a5721aa1174f)
(br 74
(k 6 11 0x1b8c50a9d629342916aec37048e8055fc90d242fc71f847fa1a9c7ebb05e035398d491809c7178fd4e37350b04ff9c46a0aa707e8e2c7538fff3501493126206a62ee371967)
(br 68
(k 7 14 0x6a450bec3553969820e03f6ec131081a3617924e2210544867c8a69caa894507eb52948a243f04b3c8c5a6a31c4ce245154074e891ff582905bb31024270489826860493fe059722701f79a87ec5059690d24b90f8a47781a24d47e8b2243e5d23e47e1a8a0fc521614a34c42d1fe8908ef895a85e17019a87e5a430dfb315b9560908695dd346c65dae5)
(k 9 19 0xf0fe8ff7de7b1144f22a3e43604f78365a13114362d77827cd09b97aa37262e510ee36cd0af714d9062a2d96ba7c3cb7689846c988dee64e149503f41ab5268b40a0eb091205c70fc21c72f00f1223e4e29e18cebd812c73d89d6e9f1ee1c3dc980a354498e08311d1f9129d214d170b437c8d967c93a04aa634e068c4fa304ee691ff9bf47734ab85a26b280d5cdb994bcb963910e827fa152ab9913b04d025d039a5161d03a9f95c9d8b81210874fabb714e835b7528ecfa2619436053e0703373646fd2b8fcee4e8149e1a0b46a2fb0285a050b8bf64272781421e37b0df2d913fc0689c7015734e6214febb23210e1d6e37f54e4397ecb8e141732821555adc8aa078b055910d01be9bde94e26a55c6b93f49e2865554089c3623074365e324346e13fc3a2f7b309d81a1d835021b47d8b832dd0d30e4b984d2cfb0d0b4429511feb5274bf641b0995e9c1b09925c60313ff1c650b91bc6077b31a501fe32c35164ff05c177b308bfe0b987759423ed0a23138122f3b87911be082e23f4dc18a140fdd92be50c3713b705cf6a701a145aa3fc0906bda9cec1b299fa9042ff92a4aa9d75d381ffb24972ae0c885c815a806eea926adc453e8ec4cdc3d765540627bd191f4060284cec1c8d0b81c36030b5a934868ee067c0953ae423e4126207710640fde460c814692f074422e098843a31a729a10b)))))
(k 8 18 0xfcc285028642b4c4347ef6350b80b86c126b0d874f81a66278653aabb713e43c6e5b97f60d268dcb71906d233e0184c360938f18078a052756e108fc06d9c50d9694e350287fd4f1f064c2050f83fb363185c9d0cecb340296b7714b700c928104b29b87e5b919155e9110b4817ed2694a503522dd0d864476fc66610abcaf5387f66ee4a702914331918433165ca1c0a8b10835c46b00c4d727e06a1d4a4f07924694383d4b6e6a4e07c361a3503421230d85c1b11a9c2f5ad201446b7ab3306c267e04812f648a3409170cd9452420cb84861ae4c349507e9694e170293dc23e1f53424e8f42e3b198063f0bc12afdd0dc5eaf1fc3982171e80cc13b2304c7a771ba44071a00c8d5e6535b91d)))

private theorem closed1_13 : ClosedState 0 238 (0x200000000000000000010000000008404000000000000000000000000001, 0x554415400455d5049501110001000000000000000000) :=
(br 144
(br 100
(k 8 17 0xcc0301e0314e2d6b27f9892825030a83c66073f1305aa71f92cffeaf3cb440bfc1fb0b988187e1e7612c717786c9576ac9b07802d76e96de42d0282c2d4d814f26105a898df8614da9c9415128ec494a896fcb6ce0b19cca25027bc5b6eafdc401039c6e3ae0b791d16cce0159c5a6b1f82c7a228144b1fb382e842d279c46aa71752c665c97417658492d9c17f8582e3309f6cea7651d1c40925b38c216331854e6765bf3105c7a054e9c4278f47601032e9c474211ab86fd361c46625278eeb8030a23ae3091fd48cc1e160180416d6f21350e0a330b80c3f3b0c10bfd34150bbc848e83d28ba3882606d1668037e9a098675392a2fcc2fec0bee9466a79b512d8eafcc5ae0e9342c250f75)
(br 129
(k 8 16 0x124b05fc9d84c9514131186c013b3f0a80d854324b220c9f816870482e4a3349bf02ff438fc2c752a0484fb454592c119bb3a163a02c4a89bf25a48851b0e804fca73d8242e8b25846013f6b69002e1524eea699617319dd96742c4a1200262590e80e8553774250e161292e1414760490e4a4d198ec15776ba51163f35a69a4192c61229228fc4d3b6f2972c53c28982d850c8547e010ddf92874571227163274261413318242e9a2bc2454448086c539dc884cfc8505c07d63f1d091154d03659250258ee30a13ddde43a0eb289e594998df85f994e0deb2360315a9e6189538460ad61453c8a3f0d8c82a5a8653aa71b0125a9da7a9d8e05229689ec7030b0d)
(br 146
(k 8 17 0xc4240aa21b0066215a1fd9899c241ece2120531e35109e3bd7176a684649d0666cce01968322def5387a0ca6d0d3c76b20953425cd5f8861a93d52439887f64ad1190b564a7628093114ba8b4031e8540fab07fde2d09191d8e21f11b14159c0f1ecc22d091dc9808421f019a71ea6d0e666509a32613af5b14494d995d68705c496588c2a17ec38ca184237b1d3c6a610329b512cba848a7013087dd619c043e230cd343fb19055d15c5207f9bc9a0ac88a56f1bf29230b1c5c9d30837ea8a7ee968926f08c85940c761631484363d0cf3a350654f9321fb859189ed3e6c036187028ec7ba5d3c03611681424211eaa2652c88c2313c2556a7935d1493ac1030b6b)
(br 84
(k 9 21 0x3dc0606a051764a6da4055b1d1983c168485d118483cb60a2e80cd20f35bf0d4762bc75769c0a87e451d81ad8cc643d0031d85c247e5aad9d5a9745d12d396a212ea9d843b0a85c9a5d0501203cb0aa9c5c848b9a8af1d00854425388415538b8439606b6048940f0942556b951274fa9b1eebc30884244aa75d018ed723b7f4a16864bfa703c211e8544d565b6303c06ca13ec21087defcc7690473a065d084921525006ad211909458426b148213fe8ffe620a92857ce848ec0cbb5780c2a08d5e6a32b2c244a11c3dfaed2ac8010050d4a9b0494e97350d4020b7e2d8fc3a5f9943a1f83cca9a263b064424f0909e328925038515e3a010148433eca2051d0a87d3121a500eafd455f3a12074b55e08cee7e65a71854e420f44a68651fa1a5c4a49874bff0a06095762332abd0c0a0913c6a02c98cefd75e46493c2e1d4d8ed4a18afc32ba0f2517f203fa86590cfb83abf26918210aa6b5cf457866fd741e128b75)
(k 8 17 0xd8ce4fb0de13f31fd98afcbf2687b848140902cd8f728b38cc03258cc03239b5fd8ebcc9a31c0d5ab662d7750065a24bbcce430766d2c675f8c8874e12c1255885debb5a671692f4f4ab23dc8a613185c2d13032ac12ba2293c2e3084a1c035d198f695ac118cc843616486427b0b86efc4309b2cc65d9edc27ec73a972934517726193aa781c293a2d028ceb22cb44ef2e8064abd19988c8633398812ad4c53c5a05338fdae94333581412190646605931124a0f2e49109689ac6b4d930385006d12cae44b0a02dd12c8959c669a337e1d07b538745ff5b5f9283c16864929a1d00ce22516864668b01f943228d416b4afec662fe8ea541e62d7677501)))))
(k 7 13 0xf244814763cbdc422309690f291050b674064b2e8fadb4082c1fe2ae92cce6602c02423f3c8cc0b4847e29132bf9a56fcb51985c76090ccbc4a1501cf91210251012f05258e837cac874eabb199c23f299b0f))

private theorem closed1 : ClosedState 0 238 (0x200000000000000000010000000008404000000000000000000000000001, 0x154000000055d5048000000000000000000000000000) :=
(br 162
(br 88
(k 9 20 0x703fd038f0531e8510bb81f8d9440e064d1d8c91081934a45732158cf4aa64c84cf766b1402b63f902a0ff1f88c3b65134363b5aa599e511442acf3f184e6271184aa222e783fccf6515c4e9e061cd4b1e394288fa725cc9783e573989c42057dc6135bb118730a8bf52c24a303f99920a8fddba233bc96a78d42838e8ad2535904022f1c8b2a333b345566ae8bc72b59b0383fa3d4923f693d49a5d0dcc8ce3f92726c118de1b071be04ab37321fbd4364e2ff164aff50044af5672247f2ae061f5b70fe437324c87f272672b0d01c2ff1c8ad320fb0415158948844110d284f9056b15149bbaa482721d8ac8fa904e06ee0d5bc3ff90c25163f21c1c1f6a6398e456008e4353e3f9470bc1a1780c2a275ebb89e0db589b628775d32315adae1fda513d0ae64a0d47e7551c488f90dc29059c1293cd4ea1b26574250713056253581884ea13c3606992eb48ee2b07da9829539140e5d208bf5c4ab595a64e5b4bd10eee23c723f93bdea396c99271321fdfb88c9400c36018f2562905323a8047f2390d19)
(br 90
(k 9 22 0x766f148d84c0aac91992170a8adeb62946944f19dee4d433a89e677b0fcaec97709ee8c0c4f1f84c2a0aa4d1409aedbc658a24dbd12c20aed89e094084c0a01a2854bee4c52881be4c4351f8871426064e0d803f50986d8a3dc9d4b640d80ded9c65b4ef7302b720fb0849ebb658368b3590c262a0a8842665064d45d74a55d8427b3f538de961fb287e130da9c07f8fc968b150d4aa2eba314d64a3f32832452fb902a128986c0c3b8a954bdb421178aa365d138486d3581b9861b907d82a4ef086f918bd92d4e0e0a95d566f320a81cbb44975acda7303ec5e5924c255896b8a6259b90107e9d097b2933391a62094d3dc6a2f7716413818f6121732a065e5731bd99548dc748e4101b254c8a98e99228c2c722bd818ee3a245a43a8e07d822d499cc21d0c85406494d262677b0f81902ad014363f53929781f772094d627b94c99c821d138f0bcb6052399dc63155e4aad3391daee3095ae376da51dcda995ccd94609ff163754a351e542551a693221db6091b9b6f55b2aa31d39)
(br 112
(k 9 21 0x9c3f9171b92202a3df51a188e474bc2f470722b477b8943a2f0345eab2d8b8c24d14e1d1c8ace65fee26779154ebd3a8452990d1c3a479d41a2b2f6708612d617ac9a8a539aedb65f1a3e85fee00a86891f9159cd6593546e5948a515a9c728fb90e46a3a23d72b11394d0c53159a8e4271fca388fb90e9e918478e4bf66b9523c726ebd9f0a4c2b13e84ce6bb1596a3e9d83e3387f2cd43358e4a4671587f26b1cdd85d1cb152874e65e1da35962b1f47e5e3d23650677712884a662125de5da2dc978b91c868dc139491b721fc8dca6628e13ae48e5c853291da38344aed034bd9cc31e239cc7a53411913cc2590986c722d80d31255e8e544068546e2f14d1d0c2ab3ac88e7220a3c723a4629ac48e2f3381b8a33e680d7d5da44f42611864e5953eba298a662349f8a629469851c0aa18e807f25e9ff4739072bd1ba3cb8c25ea388e2ce60d78a7b09828fcaa8930964941c35834ea9e10c9e893092839741aeb9c8291e8541c1a0aae80e3d128e4dddd72da0a8a41a358e5721c8522b2a84dda39743107095b4b20fb)
closed1_0)))
(br 156
(br 138
closed1_1
closed1_2)
(br 88
closed1_3
(br 108
(br 154
(k 9 19 0x7700a450e987845ab71e1923c33c789453191220504bb8947f60b5b4fe8d103048de1727daac530707e2ff8126e25030f344ee810dcd25fd0dc1a2b0f41235820d1294c163a9a13e0b0d0ea0832d10b8a66920834163a794d950843fd7780c6e03fcc625aace2074d00cbb1e07c595607092702fd9c71cc217ed345a1b0d416b1ac3acd3c83ec1d1a9b615938a707f8847ebf3eb181f61d03e1e1d1ab28992c534092cca108298c0a9f8d4ee2607dd585b249dd82210309d7e0f1f8d4050b0e94dcace0143a534d6903ec24e787c0d07d958482625834842a3d0381e633e81801878340a1f4300cd40361091840a8218426065a558241f6d6a23dc3a7e4b0423553878fa3c258251e3a51e11286c5107d8126b02cd64e12c129a770169a4bdd478e81f61b18d440c3b1b86c1e1407d9165103ec7c27d9ac0fb12502263b030143b8944c0c0e478946c2b14f8c7c018210feebb89a893d89565d174692fe92c1fa1b02a0309c2904a63a256d)
(br 178
(k 8 18 0xb107d85c3b0c68ddb0ba2d34871ce0958ba26c8436511cd88ac643916d74ccdb275b61937538e447fae8a8062f17492178a97e392b8d11fe667091f62f07a1c760a83c062b00c5f90cc6ca8d8359ca754e9b15ca827fca99f29a6f1ee4b0f9aa9c325f0240add94344095cdc154d34a54055585c365e2502e2a27f6040fb031bc1b691282a060865574e5b40e4bcba2a191440fb1c956655d1787c284685655ac6207dade3c31ce85c07d89403176d13a19251081f61e8b090146e0db3d0c120cd2a36304c6362e1c824874aa18181f6218646f0b51910e4f6712192cfc1b4507)
closed1_4))
(br 154
closed1_5
(br 152
closed1_6
(br 106
closed1_7
(br 104
closed1_8
(br 150
closed1_9
(br 174
closed1_10
(br 96
closed1_11
(br 92
(k 9 18 0x1be4ee6907eb52e9ae5a21b44d653ba37e81d076ecdf3365a816b43c4a428420a0385f60fea142c610526542c0a7fc0e7e0fc0b3580a499f95289dcc1dd4d02c3f292d4b4365c7d168340d235db89c221a9d147e9325da2ce02fd970b629c4d138adc0598bb2716886bba6af6846405a68d645276ac34451f85e3b3325c229fa5c86661a5a1024253e88024fb46a6948423f28d687102b466c1605d6dd8408fe1ca21a3eb96b48d28434833e321e2146b42d2a887d679bd22170d2160523330b4671a114c23f938129405b289f2d787288c86dc8034fe8322d01a042c970e95f669038f4ec1f0bae438805f476032d38c9a32070d1221319a96e4455a803a72aaadf5c58c00be96ab90b406443e1703c580ce88ffc9132864910ebe89876031783848610fb54fa62dc874cc0206404670213039f8162d1dab41a1da2c1a27f41aaff1f44c6504dce30c8360107b34d20d9980a323588c33ba9a41174462913464ce20e689b375aa6047720d0f8a49224866d6340794d5a32568648c196bdc852848bc2cdc4c0642cdd162955014061488c351635ca4067e5294e16052e8ba294365813547)
(br 72
(k 9 19 0x36462794ea25a47e4a85a29792b8039f016ec522ed0cea9d8d0b258784213e46c2f0d2341a5a4b87c21459245c1422ce20d913280c845a47c80626810147c3b0484cd2af56a7c194fabcbfa369e1d80a810d56a157604d78b6742f38a2c5ff869160d0e8a5dc090fd4842973881b524600ea42d2f0c5ee7404a2cc48ba9043a16398a3fcf69e0f8a5161b024760fcb48a014b48a8f9f50bc7e77131e41a36098dfa31710f0fa810d1f8810d770358230435dd5c2c0d079e67c0d84c52ce9a05c121e772d4123f05c06aff05d1f3ea712d47c3b1337190ca8ff3d8fd161a674325e1f86c0c81faaa43b715d1b3e1f0a0bb58080ba2cee7d0909f9691a55262ad3b1a5928b87071f4462918d96231346c2425c15a476290d9784d1b149f898761b148847e218ec5e4f35a5a2c3f87815347)
(br 138
closed1_12
closed1_13))))))))))))))

private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000001000000008404000000400000000000000000001, 0x154101400055d5048000000000000000000000000000) :=
(br 148
(k 9 20 0x193891262be1105cbe110f74c4fa30447f90751433664e34d462fb34c644b048b4f3890b57c1f11845ba6e21e546e0ffd7cca119e8ed24088b45f6f318f86c25df97edb3382e997eeb1ed1a3f40a7ac0ba61f0451fec174c3e221a62561b8ec0c6a454d237128ec5f289a4a56c288946e2b11bf0680d138f57e5669d30101a02004141ff0f8e20da7169582b00d8b4d7e00868c81fd9718349569128265b665e37afcf732e988d46168d43625c4888353d18c6ac2690911faa33494829893881446a3b10b436d32f1a61f5f438dc370cd317e6a712f8344a32720b8227598413b0c58b9e8ec0c8b9488b5f088879a2a159782b1f0992427ec7c4205171186a5e1b888239a1bb11bc6a170d85b611a85f22104eeebd175f1840a7a084b61727510e5625f7e0484c76571d184bf0509262f70a47b8a25fdc8a148f41764448b5f84cfa3e97b7ea91e835bd291111fa5e492bd30456a88e98222fdbf556e45370e9dca21b320897c9205c24925fcd17817089b9bc862f319275424a057c29114505e6e3fc82212498b1aa01370e4420c809d80e56c026f2e210adf42b090426e2be3599789904c9246be093d148990c8a8a446c41f108de2d909b92464b089c521711264420fecb4f4212f0f42225ca45b9a1fd80df8172fd8c4765f9a4764e2f1d1a40a8ac923b5f088b452b61d194432931c4e5a0889ca216c7c3a6fe77f4633acd5a934c83e1d5e8124324888452fe4f6b70103f2adbd373480366621fd8560ac7c3a6201bf0d0b)
(br 131
(k 8 15 0xec0200a69d57e319d49a9f5fbe86258a64dc5626024621301268dceb1a4f819710110e0256920092604388c92c1ff85f2912b0323bda8ac05f40d804ad661b89b0e16461586e462a008df6972186e994991c081c3400b762d4d5b8c44a163a25404232b03877012d524993493a210c86d233e261e1d12877078281dbeb5098eac312a640e3a1633526450d14876040b154100d491187cac0d01c2a121301d32761605b4d040fb383)
(br 112
(k 8 17 0x17c6e85f637fb6444be5a21dd80d5f699dc641d49d6a123b0293ed306a84028e43c1a2232349a6090d23014be015a6224f77664584542190877619e73643d2fe6acc4d190bec342c8b1b84c46068320a114169c2bc716bce138682c7625974906e250d0784c7b29c15240f958fcf716878965c4403e4ddb2273d03227c8ddbe15888f4ee1ba613a19882b570780b07acc140b4f91f67597698c4446489c2e22460917e396988c5948eb3fa5c3e251f93c447a08a0c7a7504948111eec9fcc4971e97c053114858051f4493d0609230c297189fc446424a2c2b3e0d13f2e050c20a9772f58268a83110f4107f6c95b8d35a60fcb1716971d992eeb458449243310ea9e4a0ecff2430545607c8679c19bf0b07)
(br 140
(k 8 16 0x15a7c9e53a7c74c62d274262b86216c30ac4c7d221d30c610d14bdc79058ea44613181ff0d2fe45d04141302e811bb241fe7d02b6c7d6505f6b14f898fcb8493f3e84c6c14e293506b742eb53231562354babc2d323e0dc5c3a5a1b09ff1f92c0b0d57274978627fc3e972792ebc0a4263a1f5727f5865050cf71b8143224a1cea0d4fb7c56161d599c826114193c6aa710456a79f3a83417edca314a8760514b1c2d040981576166e833c8e80ff0983457958ca2b0b418b9d5661d39025163b0680541419e47446b7f9cca6f044eae7571b9aa1d5789d6c5cb40516d7e1d12e6f3e758b215f)
(br 92
(k 5 9 0x20d3e772f8dcac4d0225f93370b176163ab3)
(br 88
(k 7 15 0xff3a6230482cea05c1c291122c2307089fe4eab63aa8c52c54c98a993b1d34c4c9a47a7523272b8ea9906a9910848ed342c340229a16e5698689a5733a8cd2872707c7a1d3b491f4527b869d41101c224f3b869a74d0e13518741121c343a9c43a290683b493f4068a5420f27663f8fee576bc82c3b99338225f03b4c16990d41)
(br 84
(k 8 16 0x128b97ef412012ab919957d8c7618d7c127a6e6905215090f4dc76194c6630e0ecdc1f20490c1f3b81c771b1183e5356c1b96d7cae91017351f110223e9110a484a4f071244d43888ec7a377e066c4a20647c42148dd465b23577525462348dec979b9c5c1a9e7322244a9c1c03a061c27cea33cd7c875188526fc5f519d83b5fabba938c2c703d171849e75bf57254118462df04a3b2d118774675274f9b8e83b518449c7a3ecc884270fa34cf1858ecd51848fc3e222e208384d158248299111b07c4e31cc86c630aa9c1c9f519e91874088e89c87230768c7d21250d)
(k 9 23 0x74491fa370f86e9f06f051a8a51a65d30f88931e98b46a8fd2bc3eceae2bed121fc31125cc63798c2f1a8118c4524491b36489491bb0c364ba9d860e460347ca31b22c226e8d4dc1b49310f5125b06513a70e04a2c32169fe40c9a60f7e920f86c298b05a07bf491e98bb93814b7b2d6c149dc2e1502fd5b2586d127f905476fa4309e98319e9c4148c1c921fef4562b81f25b170ae971f8646ba62b03e469abad94888118de63698ac5c44f4dc0487c36fa318afb0647e4c5a378963e370146a05c7a130525b38df4d5c3607c888632b81f2222149bf1f43510eb6355f87e4cdc92be1b83e910c62fe939abbe37d30d888c60d47d7d247a06cc68927224ac1b071e918683544b08c28d0ff8ca4b1841ff11236ec1c8724af8ec766411044741d1e97c42796991432070f312cd168be6bb20e8966110877dc0703e403e987422c23517e8091d0357c7a5b267397c11a6868777ca31159d5a05cb4d3875683b49698dd46aedf632673449458223d1d10bd8228b28d247a1d1b31272501c32710e844110e8ec3cc99f43a9e2d2fc3a0d69889147263623070ea79fe416c8cfa1908c1cbf11577500eea3fcb883aa31a55d249ecc30885a608d46751104624234fd95700e2241c174c05fac2308a58c7f8933e987c12d120ba61fc3110b5243fc49bc8c111b2b1dc37321dd9c33a5c44bf7a449b86c3e9255cee563240a24068a55cf206b086c6189110768133ab9e40d114505cb64e8a4765f8916cf32696efc764fd991d41))))))))

private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000041000000008404000000000000000000000000001, 0x154100000055d5048000010400000000000000000000) :=
(br 152
(k 9 19 0xa394c1a07d4c069cadccd2aa237044939727accea53b103f5fc794c3edb6f04b7b5b83d15a5d155f671e99235ee3507fd4f34cd578c69114c7a8c0ff984090ac794d1d32821b8044e02a987a3357c7a6473a24c71ea34ca0bf802530fabcea478ca074fd8255e1afa1d41cca264fe223e0487d12551a804353f471089ab92631008de3192c62912bbd8ac022208a2d1a9137916113d0020e8f599fe40708a1bf8226107fc3fcbf90cb38f5301ffa745c3e1b4c8822b6f55a447d01255222b39110d011578f009ae2b390049c8f02a1f0088ab8ac72a68f0e32abd32db3e8220e228af8f433a91e753511ce4ff0e92092236601a62223e07fa43499880ab42933452af4e914449218d3d1d041f3f801871a9fc668ea60062c0c6f6bf57b7a461c6a13c6af6531ec3e8a43cd21c96fe2213cc2567f54811652490e96f61ab350e0233478f35c50dd8d426494381cac6603922ab038892434e5dc15912638f008882213490de22c98d5483e0107201112b35002230e0387c26018b9f)
(br 108
(k 8 20 0x116308aee41a44896332d8866189bf1499a43b363ee48d1b8686f2709c342a6a223e06ac405514440c87fc8655229fc0c93838a413c21ebd988171e8545622218343d1114827843d7b17e8d904774983fa1c0a8f11068a4aee4e4431c9094e708fe058f29b0efd4218b0d9a275086caa6604e6ac2a1171c82e07ed868f43dfa08341549cf6297f6182905258968903fd5e4fd61a08e41a0e3a0afac23439de4c8a2a6c40f8556c1a56df28dc874bc0b8ad1e36096537f619e8ccc6150e8f972424173)
(br 93
(k 9 21 0x4ebd9ee551ad99387b23835763e068d8f7725606a9d261b81a921b925ee221589cf443248746e0e62020d89c7bb9ad04c9257b5d27720d2d4d47d0a83444e63e96a3708ac4733e846ed940d469cccc459f010befeb92191c8c0f4aa57ec3abc4657869cd724b4f888d877c8f6898b2f83fec20ff55ebb0ffe6131451d08a2b258d8541d3998c7d427b2a97c78615af091e0ffab50c0530a3dec1e8443a026a0383b1ead450339313a2ab566430932198a3ccc0735d4ad308ac01b322a8424989ddbefe0088c1c22008ac1ff2181c4486c0514017f50868bce610ead312b08cad59bfafc3ea15f17dc83da3e4269d2b470bf7b5daf8bc630d228111bae4c4048e23098fe33068bc6e3c647d1588496af0388c3988c1a1895808851c2f04a5f17518bdfd1e518343d805856aae73d71d0dc461b0ad66d90988d1ce621194111c4e193348273198ea5c5f1f005421cc745682190ff972192381c823251fea70881c743b4bae46c3e8a02aa711238a77507310e63a570ca0a1a983fd9959159a4123c7f2bbb0fb1e662306fddf3b804560ce3c6fd3b8ac0222490ac8c340ffa00c69fd431ec5331d5c8118fb139)
(br 105
(k 8 19 0x2287fd4e49598fa490d0ccbe471392d76c37f0f68a23b08c8322b2edbf60cd9834521e8a412dfd3f6a3248688a7e3c111987fd2484a131f4221366abc7a381c0ff48f1e4e06a5786cd044340e27b3047c86988c837191ea0808fea70ca3c860ab3432273f834048c413ab0c7a42438045628c562500d9938a46cb30089459a3c7c4a012710905ccc30864707fad42924b24291d91c7b9a089cf0d140a514f6bb5a90c448efe198a48e5f618f154fe61007fe7a1cbe2339c788a081c742bee3c02139bcfa8d0aac442523784c8c8f2a8f4c63f91a3802221e8360ae1d620506c788a581b311ecb60d2284c362323c78840d0119b9)
(br 72
(k 7 14 0xae3a2115804ea0681bfd1cac4a022161056398ad6d1d4cc30680bf4f67f76a3e1959d4a672115ee5a99f68e72313994c64296c8b637730a4c21a329f40ff044e75e3f1cc11179cc8e0a965f9d6d474012a918acf5069fc46320681a17da7ceebb15ca9c85e1d1b8f)
(br 96
(k 9 20 0xc3163095f6375f248a4bd0ff63f330ffc522207fc86ea248221fb31868bc1bc921532af8bd62b61eb187a291106dc813d79957c229f034be6319179a8691783febe111a89dcc450480fd3a9990c61cd17c30f54cc44921a73335ea9f0bc4ce6189ba388e2a8f4c3b53166d98092383fb66930fcc243cd39dc88d06a18fc7a4a2186619ae53fda8f9098c88d6dda83fea7067279afe020283fea737ea43b998a456be8d1aa1c21cbe471b998373f998a4477c56490d15f6472ddc8776f94994faaf08d89c8350ff8220d7f0125217da8650c4ba18344302e1b34a77f1b8092e088dc14ea5515ac57272460ac35192d52c465e3188831864445edb870d1141a1f92c3fc2010cc963f7b271b0caf61f0bc22274307a5f2fc804fa1ff098e42fbb8e4cc21e683fe677f10c05259d472357b1feeed43d0f83e1353b6c447e1e87c6a4e0fa9cfa2764d785e238bd771adbb54511486af0bad45e250a5fc22e6148df63d8cf3477c30ec5233398051cbe5f92c2404847348ead3921c1a5f134d4337507a271db79b9ce842b9957622472f9cc02fec23a1fda5c6bf1b82266c32ed9a192282fb4b0914325bb91f03e0133398be618084e1135399b8e80a1f0e918bb2730c76840cc9c021d111b53)
(k 8 17 0x539fd6a2f1e984694b8a57e0a8451fea5e9c56212ed857c3f90efc521511530fcfe3a914320ff8ac45098bc861da73109ca62b0cd9808228c8a40546c55d9ecfead3914c3d2761847e924c41ab311d860d7f15a66afc124efe5db08e68635531f03486750c8d41ff1783d276190918337f0cecd3326bcd4c740660dc307ff5dda7f47390188a7270d1ce6b903fe1f0380d17ac7640761d9a4cc5aeea01ff3d98434e786560e8349424d4e437515989989f4762ae48d5d81cb60d95588cce4bb12426b931238c808618f95864a60c8d7331fd7a338a2b390751d674c70c1f90c94d7e39013705)))))))

private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000001100000008404000000000000000000000000001, 0x154500000055d5048000000400000000000000000000) :=
(br 98
(k 9 17 0x4f0b9bef20d1391e2559a0c21a8c2a26051bb693a370990edd7eae2b8e4cc27809e5061f298bfb5e938b3015694d0620d0c0aa31f0063d5c7362418a60500a0d6609518e479411d5b1e40ad5a8c1d132491e016f36e458a535703c02533708c633785deced3d8e94ccc4919ad86239b18724cb357588eb4e914c59a0215d628928b68760c6d3947946370d1f4c69153862b71c8e854ce7c8747b7d5a01a1de737f80d3358c9ab5142d9d00d5f8755c910490c7ef6a18f16c0bafc1486091d01376c7341c47404daad790148898d2e3b0d36ab9e50435e4dbe6d33589c83f2187fd4e450963a57209683a572d90dc4338753004b68703fe3a452096e418936855b347914f2411f423ae6d2d05117209eed4aa2d25b8c180754c5feda1d8eb6d1323c41b737f94c4aae47a1c723da454e1a3b330e42971b19f07)
(br 106
(k 8 17 0x9c22eba84aa71628ace45d87fc15772995c059f22dee3c2b16a25d747e68de6317e8aef6458a42aaa8208d2a333b959151e412b89e0c2387fc139694c86f229bb402a984f532b14f343fe14d8d3a1b2ab34b50423ac54c4f0283aa6828a10c6a3695bcbd8552296b145631d2e5a2314a09b4e409c3a7b06ab84123648acae6f0e2ba4c1b3e3dd8c78779f2b87e4f4744812bc944ee579f2996d044e8f13c4f6306220dfe18ce24305facd0ffa387542a6822d834229f589c8221d7913e3d2395505621ee2d1f6d27bcb6e0c8b0a84caa159e8453eb18f08357bdd88749c241587c36a0a18d4f618abe3c413c968947215e688df8cd03f2932b94cb562e6ad8753e8e04aae8e2b8ac0527f5a4c450679417f)
(br 146
(k 9 18 0x881c18828ecd99d169155c1ed590c0e182221df51ec7b45044dfead092cb3e876ce540fda9c3d23d9f9e68aa4979bb4860891c3a6f454115ef51711d24af03ffcd7107fc17432301c740887634cc11048ec4955a18d43345075563ff6f875701c04c3a9c0e4649690871d875164c03faab80744a64568a826e00ad40a2456fda18cde22f608d38826eb557334cc4755adc0e371d95cfc780700a1801d74ca292a822b0443a13e220123ebb4456f7662444412691e8111eebd0b44d411fb4cc046cc8e66f60391c5c472bf49f5b999a69c33208bfa012bcd3901d0e08ab80e3b218c2070fe88e6d1caad0e67920391c2dd5c246647a24828639117b5380b9bc4424873495d0c764e1aecd13d568733391d9961366570624804ababe34ca48adcae433795fe57eaac013d04cf8174884a550601e701c126e221bc4e91009026e9f1987286220e4aec61f49870dd051c82937999950c12371103be827892d5271e35418e4558e46e22021a811cd1aaba0c97012b237f)
(br 178
(k 9 22 0x25c4a77008eb22a65e48207ffb320915e5dca25625cacf306159c9da9306a43278861dbaa605fa41c56b93d1306144428103a99046e2ff039488de138b7700dd801791fe5c797b479a8397b25dc4833a0f20fef3a4444158b1c5124f1880a289d15038fe05209180e8b1da4a98e20d685ba7f04446a2723f9c47107131dc19588913219a4b61a9c42a1ffa2c927b48a061c24bd83f6cb09a2402aff056cb45a9c4c6b8ac2ff11459a45f209a361dbc0ac59243c13249d83e51c531d81c1e498040f530cff1fec180286bff1d073bf888795fe264828f116589126456921e470517c8630af3ab5220f5bc8121924de02411a45fd1f07a388228cc804a71ac1a3c744c20a0c861fe608cfa268113f67d653188edf560283ff1051e3d8aad08a225699299b84689a443a8e073b570050639b1002fe8f1c966cd3f9e4620147889ba5d8ec5a565b85f25b3b95fe1ffa441d3b8306682c9a0cb63c63530fc2fd08822293fb795fe00ab7938f27b75af9a3b3912292a90c6ab490eb2e344fb0abda39983c9e81c42263ca446e0540e17fa98158f29ab81f22995c2afe260a81cc7968e0562c3d621207bac3e1bfd320f0fc1ad9f5914bf21af6976054e915055c023183c8218c3fd0290c8e820ea6098132194f5cb307f7b55c131a86c8609a38f40e0383c221509790f4a20b57fa1f3c94c715113349584f59a64440e09b10d29277062b5062220c1dc4820d2497129904adb28e25396d)
(br 176
(k 6 14 0x10e563108127a2aec05b27da341fa4a4fd4156abc7849099bc6a038ec99389260c3915baf2df1141e1330468adc794475be397f)
(br 190
(k 8 15 0x4585ad123115168157d8ae45491252237b489e4b6c8dfe4507aba08860f2283fe3512c421887e566e207a78d20f2b80f92d95cf2de820489c2600cb814692b904ff79a00e2e0f0aab96cfd4c971a802463f1bc4a91678fd6ce46f182e2790fa483e82cf1764b1381d023a4925cc17920918a6613c897355e0c12d5ec2073890271055716c8323fc921d270b8b56792404de5d846255f241d0226f12ab9fedec412da2c545da246a7b572b09c86d91bd04727f1e2bec8209c4c571e1da9)
(k 9 18 0xb627a9c7c024455cd2f61a89fa04ecd169ec722968492288c1eae8219a3bae3f158416683e48cb328412712b66a4d6dbe720f45cca678ec4e431d025a74f1b40f122b208983b32abc0f823504c0e3b07b6a4912cd208cf3b5b59a0289b3378948c0ec5926576f0938d3b218e52446b70604cc48219a41cae49c404491eb3cca3b7b0440e836e2b89c0e148ee9c6f04bd8151582824726c8ac1f21d8b15d4e92235b16a462b29caeb6d31e4681f22d03ef3060e8bf27b8f23d248f232081d118456c6a419087cad47bd8ed66a0d6d041eae11b48de720632aed07ab904720ffc609bc62ef1608aae833b558e52446b656fe2bfd9e0129c03e63b0785ff00b6807318988c012b079b4de009bcfe3ad24588fd01d242b41074ff1e0a4581c56492b9d81e861ff44e56d4c0f882f3b72d83d5cd20798cd216d3c86469b43a23f31a4234ff8741e3e3190bc8055b34e6a984a09138d2570484c2ab7039056a2b230ae075b497f1041fd1543a89b329826536f15c122310d256e0c11119a4e5445b90cdf06131bc4a721d95e3c530e4142a890152c6303f46f4310c72afb760bf8c93189ede3c44531bc2a2604c229e713933cdf1e7e6fa25ba1d2d8148329a1807cb19c956de460394c890e95c655bc9055ad98f24da222bf48d5fe00a22b6de31a44266d3b4933)))))))

private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000001010000008404000000000000000000000000001, 0x154501000055d5048000000400000000000000000000) :=
(br 154
(k 8 21 0xd506844c63d0be31f99b8a72842d462729864dcae0be110b139b95c7f7ce4736a8ac407ed4ebe13d882497c8df6bd2f45c54c60df6167ab624aacb11bed6c0c85a8979da53d6864c32b34b36a41fcb6be57c36683faf9b9a4274cada854c27299283f9bb34609bc9af9461e8a64d6c19a10b037da742c8616c2eb754265e426199cfe4711c2c07f42cbc1911c5f1bad966d7a1531fe64164e1e82c472f11c0fe85b0e84ac250bc2f230fadc7968b605d6e3c6f271b0290b97ec2dd75891ca76ba84da38a9c1ff190645a6d453715858d1b17f01)
(br 106
(k 8 15 0x3a637e2923b48594d6202e1f40b68c3d717eec57ed213f218bba545c31232c4462ff0ff37ab605a67315ba10d87f0b0c48e5a16a5994444688c3ee531572b0dbae4711cbe36ac41a2e232b138dabf1b57e1f113fac48e5fb9d62472702eda672b14456315b0b372dd7e5d88cdc671b8e88d2398c6e409ecf78c8d238f474631487c3a673d8e49fa1b95f27b1eb34d239935b044476213874715ba18f)
(br 146
(k 8 14 0x1521ddf4ac782d7a2b0b46fc7864560b112f9ae2b4c80217ce7205a881f074a47a230c859020488ad47b1e2b5723966538f45e11d4ebf17c69686f2f1e918aa49650b1129d08edd7e16fe1797c3e1487e54390f922b5245aa47812a8aab540918085c78caaed20651e844c42c11468c8087c11859595c6d96e312b9687a46165a8caae0ca0f92d1185832e785c44bec31e1685a16723a0224740b2c39921ffa042e23a4f3861090e88cfaaa0897d32550fd8510925875b6236fd51b62f19194b40c87a5a0fd80a247c058ca648407a0f98f2d1d4537)
(k 9 17 0x8caa166308d9a319f4ca468ca91234097858874097a989c04a21d6458d0987cbc133d0023150c6a044e3d872b1548b390fb68a61961822704f412163a2b572ec46118b58c561505cc623056870c19a5a2e213d0ac543aa62f00982e5229c82709d7d0e011748854008a8bd7a30c5455159783a397fbb6516a7d551e968028adfc5d021c8a9245e01230f50249af0b5b2842a89c5c1731a844f0e020ca02ad3385fe162b5b05a7aae328a8d22b3902f05c6ad42604c2c05a4ae150812f3184da4e48e3c12b18a21461f541caac583d1f96898b887448a9447c2d9113ca21c42c722e0b87fe07f9446506a322b3fd865d5288ad161c544a020145a570912cda09c965a6d112f9e8e8721f008390118c5c3e31c88c8328aa361c8d170fa0465910b0982e6d328aa923a5e318220f4451627178ffcb4479589fb0b0fa1607fe110b1f0e89cc45aca0f42a2eae31a884a96b66e1f4da190102c32420640442f60e9b59eb52596cc67d2d05b1b858ac2e5a1939096155b0be43a690dc4c7c8f3f83a0af0c7d6d5c17318047d008dcc6ca490422d6587913b))))

private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000005000000008404000000000000000000000000001, 0x154501100055d5048000000400000000000000000000) :=
(br 106
(k 8 16 0x9409c6803e4bff310b3faf81cea4e3f99a7907fcbea60b85f170e866250ff81af6220e87f60e163e9085249034da3d1f72a44ac3c9d43ec311038acdd44b66c82d110c4fe1675258355d260ffe3e1b07c361a772b05c221b1a44a259b8ea9a085605b68740b373915ce54fe86759ab86ff998660cc1d5d7fe624fe8028380eafb29a3d83ee16701ccc3d1d9b8e40cd7fe624d0ff858e9b275278f)
(br 98
(k 8 19 0x1067caae5571bb146ff498cc74da1b033860b24cda41619b9c804a7f44feab8f85c3639c5ff411ba88e42781fe9fd43a7ca2e71d53186ae7909d519361859861b1c95c644989bad163b04a7c3a39530f09707fe7cb6b161b343a0ebcd981681c3a6e6907ab803ccb2e052d3d8881c65040464954364306fb3323f5ca7209110dc02574930c721637d3e5b5a90cc4051c9ca4fec683e966607ecde254c67d5c5acf90dbebd43f3893618fecae70ad48606abb7c07f93cdc5721c398858ec788f0eab83a790103a51570c858010d8897cb61d5327)
(br 150
(k 7 15 0x2f2685c7917c9aa60d2a4647c2f0f85c4d0685cacb42b548da08561b908790c835041f91f0820b1103c2d078d45e3f3ea6a249abc930c83e51ed9f345dce41d60a89c30d0f934a61901a6e2b12b0ca68220838f4c3065043c09a9f2beaebacc8265110b01)
(br 178
(k 8 18 0x24844ee2b448d23b4785811e322c4b1176835045e1e658a44a25816cb7b0221892bb5320a12a792d055c02c44053504c67be6784c6aae20a241e54891a8961c1dc480a095a9a86c785d8b462ae16f20bc338f5698a98a60894c5e076f0110fdc7ad4d40990c440f1202bcbb42550e621657014cc34dc748d068742a769994e63078d47fd24894630ffc050f9718c4c6309113b4490d3d21d3a7f768383362020621ea2793543a5307af8f484193fb342ab503f198eab55e1fd7110381d0f81c5fae1fd00532510063fb562721d825be2fea1c4d54abcde3b1bf7c342d01222b1191481c042681c34623b2b1b)
(br 186
(k 9 22 0x310596cfa6f0a27a6f149bec2d9bf22e7d47bd88636220706a6f24888eb2d8deafb6a888b956071b2d1080881c2cbfe099bfcc8f03fe891302864130704e8808270ac4e33678f86c1e8f86d2457fea9bc44fa02e0a8d02c24326f11011c86837530089c16ee84d2ad112a0b449ec1a0a138f288e46185b44720d370083867aadbd1ad78f2991e324de2e4931270a62504b74c402161dfa92db45b54dc1bef240e991391fa22622498dceed1002863b8fe5057c828b4fe3d08a9ca7f71a80544a9c1c6a1a96938a42c1fc2c44e208a5a9bc8e842531280400abcde1711038684a33db60a46b6cc46e130680d054484c020e3b8f3c92a370685fef30b01c4f323aae00ff658dc723a3b0d9bc7d0f474a239130703b89e49bc9c091b84c133b8d4f2a63a0b9444a02288a21d3d0365c1d291f0d88807f89b2e2f7c02898263a0d679251604c1fb44b441b8586a89bc128147a09cf1b9246fa07245a55131d3543e16a0abcae25478c94cc78e8b83a3786867a35236cb4a6270de5c5147924c9128e8999231b24343a0a2882c414b81437c85868c808090f8b9bc6c4418c2602a2144044e132551227bd23c1fb371d01d6f2709e64c7220e9c866632484ede911b078707e0ff3e9aa5b1f4c6deb10505a1d7907c3a0107e81f4ca765d126498c15044c184979e3f0994d04350583aa63e14d055e5a1b430f1f49506a0a3c26414963929a08135e8365402d18f0140b1c838a6966e3a14c62169505c660091a810b4a8cd24de1a0f870960fd944752e0fdf2f)
(k 9 20 0x15fa95138aa0f4481c1fe0f90e95e1b3780a39011390c0280a55f4391d10c72951ae02957d0e83e5dc114cb94210e8940bec2d2a253172a88168b3e10b30888c861bb88874cc02c82611119e7012a43a07328de1f3e87437be045beca0200803aaaf3e8c81d176fca80105186021b391550c933133019038df352390eeb8c42e3c77ea6462185dd123e010722e0102a3eb518c255f7aa00b799e0fb9c3202917d2b012021f2787016ca330332f010cc7a1f8f03fdf44ed20f80ec0adf86b5044c2b5351d48c789c56186691d6fb787ce437e3c3a229702c0ff37813aa5a14465d51119013718cfa210433e98ad410c5a0f9438441476de40ad4d63c874783c07cbcc0fae163a064a1c243e2e2262a200a09d71b88864055c010d52bd58b8dc366f110e8560109e992b00888746e727e08d177b2d5a8746305538ed2e0e9c90e1f3e81fe090946e7e6307e1f1700ab888870d87e3d324c85804f4555a8aa0c9940482810b03b6a1c8b4ca16198f2f49))))))

private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000001000000008405000000000000000000000000001, 0x154541100055d5048000000400000000000000000000) :=
(br 150
(k 8 16 0xfc832c502a322b07ffdf730f20d4d17c173daa83c1f202612be11732fea08266f3997c420d0be7a2f108348c73068e63250958fd49b8230f83e46609a680f9058160b87cc613770f226cba94d4115de8745f03a223547c460f88cbfa1d7341570cc1e416694d3997f5044d348e8ae0c130dfe53064f75a6e07d7c220f0d9583e830c80f03fc7c44df159783e2302a3e1b1108cd20d079797f5040d8470c130245e466f521d9f1073e059baf43a7739)
(k 9 19 0x17198881c1f87c443c72079561f111cbb92405aba1d1e276e95a29478391e304a41e4fd0a41c4e39d11d8bc740921a747e154163511154bc8c7d1f3d8840382c8cee7240954230f889067a924181c74231090c43e54187c25c181684773382c27e9358b06721d037ef2a0d870f1e662482ca2270255637ea4730e461d3cc1f11de8e50682d208c223ea6ea87a8a07c47aa45c3093aa047548b2e3b1c942334794211038c8af0e1c070784fd8b88cca2233df370d20d6e1fd9446e411f4b6150fa4436620a97d221e8bc65111f1be223647913063701d52372b18cfa0d888227a830b230d20c42256f8e81d488843c46ae00b1e830796c574241bb4740d4d0dd9a7266298bd4e418dbccf85b198c4441f1087a7ec47f1383ced3fa08fa71258f41e8742e17c88a6969ce0f2103ec40fa4442cb632484220c1f5f57bf81da53e1a09aa2fe8f1d07f9e2a0f0900dcf408be40a07c5f2092d0810b9f59e2f9048e854669f4aa2f9629c412258246f841c17c824427a678cc96068ccb6fe274345c2b5628b847e628f93a5a1e860257c860790c7c170157c093d2d3702ffd3ea2df199bf061e0b88c3a49270e71f109fc3cdd62be071373))

private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000001000000008404400000000000000000000000001, 0x154541100055d5049000000400000000000000000000) :=
(br 86
(k 7 16 0x4b22ad9458766d11c472517b1cc398442a3b5b1f30ce45c1c858b46ad161918fa3e88d1cbe619c868e2046452b398721a27e96a3ae20ffbd9a260c4a0883456176250b15e2a39b83e2301b66934194d1c0b2681ca6e61d8cc749c0fcf86cd9394188b39958e43d85fa5113f4ac7c931c92c8473158721646834715e0abb2a8b4762b94a0c720d1d41)
(br 144
(k 7 16 0x135a4f23703b5f399340ef21341f917cdc0ff91cea66aa2f954ea76198661f9089d40ef6160ccf6d23b23c1a3c7406c19e46221c342c23b7b2c665211c264618f342622db148245726e48330d39d796abe2e0be1a872685a0c8e531f0378b8886895ec29a0dcc8e3121022aa871d51)
(br 96
(k 8 14 0xf663389ccaa2a848fc17f4ac662a93cbe167250b0c660b0726a0b088ccb48c731580a2b498f85c051ba7d260ba443ef5669c4b41f7b2fe8223e9275466124dc5c07ec0e6e46720b80fa442fae9fd2382954674235c5619efa1e7d7a361a07fce62445d967aa716bca0b82f2a7a9a11b3c8117f81fb0ba9c4fd5715cf56cb71e85f627ea9c342903fe77172481ff0396c8ea163e480a5b22d3998c357c9bfe3539492324ff91e8241d5c35ec5a9d46ae537db246f4901d3cf51e81fb87398dee144a1ce60e5f0d37235be5aa0426ae333b1d)
(br 176
(k 7 15 0x14c0588807339e8ed42a63a470842193289e657088e86707eb5c550eefa3876112a81c7d0f8e3339cceaa1173c838aa223aa6820a6111f03822551e81c5d041d8f5424f18c2e5a3e91472b25dca1a458577649b0dbe9507199ca0d43ebe2a8d4475c93039f42c7d08cfb6802c44662e236f35c566a1a24d86255541683ae331d39)
(k 9 19 0x3353b8c8e871d2cdb406a39b4941282d9d86ed00fd109ec12163a6d5715450b0c169717fa315794c9605151d8f8419ebd47ded6cda0d2b0ced29f7186d7923b5ce61525005293d8f476b6678955b848b82f96239d9a4743a93f4340aa281c1664b49b54d5c18c16623e910b9542d07c4612e52a97f41707c11c8cbe7307c8b97f5b417f5dd2223154e6368f85d5c344f85cd217e8ecc63e5507dec088ab2ce6eeb656820e81d0d8397c2247034693c9b41633238e92c1b177c0ce851c1627f42a855be62d70b0686cc93d84c1a1cde45d8b785545c741cc5c7442da0222ecb7923811796d3aa6a086c99c4fd41418f8cd2202d6c2d2a9cd045c0fabb686c1a577a20cc5551a9cc161aa11487a11d0434da1eb2c26123db3524163e3983e5255122ed13c714161d982cb43e1687ccc3469199cdb45c2b398b4671e8e88e0e91ce6520fa0d8c1f238bb496e0b239b45666a65082c3142c290681611769e55f24f63a0225f0d2696cb45c5347412519c8227c1a8220a38cc9485440aeb8ac15ad4221ff10dec11454100e52550aa0f9438b852663d867067608c3e56df289a44743966c32b330d0be8b17c4a0d230fb4817f9d4367c957711c2277336d2d0ac2b4f8fc92660701c12349a9197a1f00f7a4d1b01c256923037065124bb8c6299f6d0540e0ac668e09230d7101f929a3834bea1668229ed1c1b0db32fc19ae2b0341d9597c1ac675691dd6d04494888c3e36806bbd9c199ac4b6229e36b7c4584406b19548c37c2560ee56cf91691f3526750b02aec8445e541544f96fb483469068cd5f3af060b1d39)))))

private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000001040000008404000000000000000000000000001, 0x154541100055d5049400000400000000000000000000) :=
(br 84
(br 88
(k 7 13 0x7f51d3e1903fa617556817118d2e21fd0f63fd2f815215ab884a3aea126e8ac3b826841fd47022131983f7c925775970847503c0f9f3aaf8ac244d118865c36f234826230083fa0d004f25149b73a87a21178a412009d65c213aadc35c4770e9254201654303a01df1581eae76b1)
(k 9 24 0xd21be43ff827be2b05dbea137ce0a7cee0239d3e630fc2a111701094129db0c055a3a6e60a7c198ea2cdc840ed3e023937190043a461c8641e2b05f9d0c9baa45602234106ca61584d1e8b98ca60473eb7113e8a88d268e9d9b89f3773902029c41c2bc21f8f412268b86ceea40ed345c2f90946fcceeb10a4223d33010894d1d5491c462bad03fe613385e9f0aa989a2503ffc20286e9e76191354c041784535ce0dcf958561e82624f8410fda7c7408a34b51fa68e8791c431da844f91d0d04944fa095bc8050aac4121485c12b1c1198082b1517c23b8b1864241bec54660f408bc842d5962f1ec59bec123a108b85a829bec13092305f08e3a9c3203626e0e80f1d029054c2d0b864956202e0737150126e4d3d19ac4050dcc10a085e331d8e8431d38b0cc373adc5316bc935043c722091495d43a9340a3a170843a0ecf9d41d7913ca602ba8a6f21710878950456390713a8ea7d4c722b2300f90e844dc1102a68cc041ff45f937199dc011187424170cc6e02193c8855a1d050840a598f4043d2b7107e71534e8b4568203c4c0a03a12a682ea05cdc2916884468286e6a21b83f24b2e7c53854524933771b807f4cd7c2681f29f05208893e92a2026a83933771dc0233491703921db888d8561b0025625348e48faa128067c8c34e72685ca107e4ad620783e5be09a269186c9fd0fca0928567277bd05f09a081a11398bfe132341531a7ece66e03aa1e8cc9f3987ecf399d40a221e3a2f91c0d03524222484c681565679f53f6730be87d86904e6a25613e551e9b91c041308a8824044dd3e021a1d2357))
(br 72
(k 9 18 0x51d3885c421b0440a088e8242ec2228171d268133ca7474466e16915464c941841ef709750291c95d10264b3a9144322954141ff4d03e7c152f91c0ee2f2099cd162a84c4a75234f8ea30af9080a048ed2e4ba2af8447c196057323679d4bc26aa83c5c2f3b1d370c2be309e40a4501412523b0448e37278a8f88d5d4c970f45e8a3b039a39fef0d761cc4d140f0d611155ee52593c3fe04c760961878224b179ffc0d2b8f4de06aa9188e312a85507a6a98aae62e5a18812495a87a3138e18fbd89e731b2b114a60f91c8461298ec860505607ca2c1a6e771714c84b4049ccb47d49a2c220753230d8c814f5da4ee510dca2770d07c8740358b860f95e94cee47d13a8c3ed238079ffcf6ad03fda378656756ccf81e054fa1abd4d18c1e1b9f3a8c9c84a0f2b81e12ca65e3d6928a184c0f9f268e60425fd7687aba7d1c570d0d24d28b98ae762b9cd3e2697751d5124f4f8d24f530951f570b86d3e690f7917ad24d3901a0f391983124de1300f9534704c44751d01f2731d463e60d08cf825cb507ae73114d35c73df4f89f2512501f24d728a107088658a85c1e0f926e8b98a6570e9cc01f041ee64a35cae97114d75239b8361444b3ec104535cea408a695f640692ef528544373e610f1a2733abd497451d54ce2af91dfe731d926070883d3f2e8fd12e1e3b0a88684dc47c8fd8a07985c5ec64190498405038270408d1ce79665eb034e68a07898bb03b08e607c96807c824e69e1933ec5fb509bfca66e3dbb4228dcbf632117b41a530ff80a3b5981cb67c37f94c32399b917e603584aa290c43fe223d4d2b01)
(br 88
(k 9 17 0x186006843a290914c02863b1c812c331cf6c375b301d793aa7c240f00a18ec67d8d4d233129d4e40bbd4241e1a9d4e42b0443c4c763e04ce63e1c9e4f76a17fa530f3f05621c75d9e83a76be0ac04d2570bc26111f2d4721f1dafa48ee470e95c02618d45e159e80d0108876d47ecf90ee330149652d0ac3907824aeb103b4856f2250041ebd1ec1ed50b874cd3e8e07c4a86b32f8f21d09730be39b319476390b86dec07eba18be3b32a286a79960110ac4361ec7a021f17885242e038a62c23a88048c3a0086c009585666b103865251600e0f909589181eea198e9c8011cda81a2f1922872010715c1e0731a3cb8422983cb40203a280c96b98052e6ba2a3a1809733aacc7258824729f15128014d4f95c4f808e45446250ea381c4dc40f8ff4e25d9ec8671c589)
(k 9 21 0x94e2790b44352c30e84ab16b93e268253e3a5107f562a6194e2a6c3193103e098e25e3b2a8e93e3c8e83ae262a75a4702261186852fae3cce7ae8e03c0f9f12e4f0fe7c475cb76a834a24d3331750edea1b255c20797c663703ba87e3b03f686c3fe23e5ec2ff7b5c21b1da2833268de5d4c436c8cc9b8a1ec7692096b8f6131d90db38a5318a2503d4a68864f0f88add07fe4ce26e12f26c511079d4e667423201abb2281a1ffed3880ffa787c0753b88ec13423253b30cd3e0f1b8048d48b266e608326f522f844a6669f752cc62458760ff5983d3eeb87620229866228cdd46e0f88d2e9f29cc48e4080a4338ea88ca2eab3c30107fd8dc6662023aae4f82e1f27ce6f239e1d483b4584446139f1bac4661554c1ac56ca693e0fa10b30687fc6a0a0143fe1fe8d6244718c0f94f81c1e0a2984b888e8b7bb08134706806af9f40e93aa2303c110d5b8cc6e1ff4126211d983e4088f86c463d03cf969829f50ac5cf0c049f27cc423b1462ae4d4fbc812c924d08973d87e58ab30dc124d19d081a733b67c3e8285a126386022f99c0898808222fa100b66e500b98b81ff07a0db333b0ca6552d0dced4f81105048f4c70c048d44ac1ab48320f5319dce0f19e183407ce223d750a680ac411808111a83c8a7dd50d3716e01fe81015ea6ab4d3ae331d1f493a111c7a0f4d28ac566ee75024889c4d5384443c3baf2a1c43fae5a87cea07b3195881e1b06916ed06a8404a60f91c460d0083f0cac08c055a530e8ac5322f540a9a98c8c111dc3d7379f39))))

private theorem closed2_8 : ClosedState 0 238 (0x200000000000000000001400000008404000000000000000000000000001, 0x154541500055d5049400000400000000000000000000) :=
(br 85
(k 9 17 0x15e8e21252ed5e2161259760700abd3d04017087c9c47ad050984468e0d4101568c8114b038845e010c81e193087c0f12c499b4e8e1698b122383c32e24e53854092103cbc7a9f0600a0c1e672055e4f07ebba81f0bc684442f71848a4ff92c2ff81e17d9ba0cefae08c53ae4d25bc8e86163808cc5b00b7440918a41e82f23ad5c5ba220934663208a2525c689f62312de6a282ce7f09ef27f834728432833f83c3d658a4020fd70f41e250f3cafe8e4ea675b341480d08ae016100e5e1e87a2dc14feb8a5e4ea20eed5ea12edba8d2107a2f4141a9c2fd1a9699646e785452172480829010aa0c01790c8cd4d1cf57b9c4661710b746a04dd88f5e191ee82830488e51492d0f0bc121c20283a1339d4642f128f4825a070d32c6a11048210f85d1c023783824a4470f0b542010d19f23fe824749c2c0701d02451d00e5a4f8e804342f068b422aa0bc3e46110d9983e236585ca403a04a430e8896ec8153918a771098081d2f2a91c525a1f0b46c4efa0686c521f0a42e331d01c121b16abfc2b5e0f8047a978442edb1d0ccaa010ba380d1d0487c2b5e034bc0e1181cf8f)
(br 169
(k 9 21 0x5fb17ac542470b0f0643a228745e212aa9a08c6372a854119ff5422108d8eec0b2d0540b372697d627f19198084f934df61d17878ee23d9f28190f0e885fd63065982d620f8b4bd222cc045e410b4fea10b40a39585da75422d568642c3c930b5da75c311da2a6822093cc20f8542cea5d86e461b93cfa7505b48ccdfa2108c6e0f8103c5e07ba82dc42467c3d62331901274beaf07c6ad503e1e5a335785a2e2317a395828614feacc9a2ed7c7c5f3e87fe6f0ceaabd224fa0c320643d842a0298c5e1b8cea8516f578547c9d6791a451c6905a2369015e8a60ff85a164737658e84861489a4045e0dc8d6681328cd3e3b1e1aed25a1686484af02e1f2d4d1ba39385a19118547e8103b3e6791abc2f2d1f4cc37826ec5a7f0b83cdd1c94011789c465dce84e4203feb52ff48c560a0902d06271a51c9fb304fe9ba7c665e471385d44229fc6a170504846cb0b93958129e5a04d79e81b85f2cf2f01488f711859d51e1e87f6b323a3ccc746f538dc9c119b9f4a78f1388f4183fe5e7f2389c043d1796e586c550ea7a1ed79684eaf074aa7a0a1b1707)
(br 141
(k 8 16 0x5523b797c5e03f1407b7fa93f3a4eaf8aa17956ec3e97facde3fd8ab065a2889c1dc42b4e834f4042d70847716689ed40f259aabc3ea386f0f258667c466ecb588347c5f1692c52230be324b1f4b53c858c0b5a49a2b0d0472d0123c1a011582e596a2b069fcbec6151840a2f0f001079dc9f282055e934308fd3a82fff0bef54e87a0c3d1785a881fe439e17c4a37630eb2c8e0e8943601159e87f5a8643e4b1e97dc45f4f0f4be1d35234b59e5e168149e1e0f55fecf2149)
(k 9 19 0x8e821281a3707a089c2c271da4ac3417509c273d67883b61c49c820ea62f96c2ff5e896a72485cfe7a9b868960d128ee49a13312d6a5f1e07b9a520d04751e31f4af62aed1d0427a12b0e82f3d082af9a350e8524ea6149f44f1e5d8cc3c7c19248cc1507fca40b3a8641ff17da93c4f0730866bb5ae782a2f0be0feb15916ee7417d084ef20ff82fb12aa847fd1f43ff760e8bd6a7d0a83b88084105c9c2d867592d867f0ff97b1e0539afe1e99ac37f07fcac3d0ddfc324f0bcd54c2f8f1f00853412b956378f1382f471383405c48c1eaad16ca112d40e2f0107afa8b308447c3d07fcbe2f2301c3e6d8d43e6d8f43e35954785e8f15f985f39e1e9b611370f85f2ca0fa3ccc1d4d4350b3d5a8273d2f98cdc8cffa0ac5c29e699d1d86338f203a39398a5616b30945e669c5343fb8f0961f0f488343a11cf40e4a66c7a08822f06847907adc2afd01ff7acf55fa9d5a85a387f6138acd48dfc17c783c4e0566fb3d17b343a0d1383c7c158341e414d177700e96a70fa480233cfa0e4611a48d554b4253f82d9a332a85a85d4948017d15458823fe9242a4619258dbf566804b13fb89781531b3c2c3885bac320211df54c4ecd5f04ead179054c96c33d21))))

private theorem closed2_9 : ClosedState 0 238 (0x200000000000000400001000000008404000000000000000000000000001, 0x154545500055d5049400000400000000000000000000) :=
(br 96
(k 9 17 0x90ffd9a91448f40908815aa9207ecc63eea8bc7c04b3445227129c09489d98c5e1949054e2268e05e927a810bc4c40978440fd86eb83fda0452be11038a938b24a4a7469ececcb1dbf85f029d81cdd1c015a99e651118689370701e04342c1d8f41b5a14840a3e7ad83655e6098f41a1da783f66eae4691c378691f852218a985e37fc1a7fd3d8dedf0695dfc0d1ea4828223d178996a7d125bfae1298f57c2fa39d80a1e84c440e2f00abe0ffe351c088df60a1a01fbf50998bf9b998e8094918c1124ea8bc7c30e543bdf0b0f452c9098ed5c0feb855a0383f44a56ab9b992488397c053b29c1103ad724926e6640978eba86319a387cbe2d9050e631a8ae02491045e353f81c5096aac52e23d0d1fc2ff2b8e8290e011f69c220707c02fe150343a0cb6d2e1523b7e1cbd0c3317869569d4bc221a6e0bf34be17a488e23bf8bc6ec6b1090bc5a330f45e3a2646015218bf4cb9a1607cbb40ffc6591110d1040237076050b234cdbfe3516bae490a42c0e0dc02de667f0d10586ea3a0081c7fd0480a5b008fe491b8058ceadb330d39a355d9c409044046f009b869d42d622d8cd17f96f0cac8c0487ecc63e720f4220881cdf603ed98800392891f2bfc44709bec3e3a6611e580ff9bed9681218ec12db6f06fb11490d1b)
(br 176
(k 9 19 0x88e45e0a8445e267d0cc721f002665aa4af8631c8088ea8f54e8a924ae2f2747222b604c2a023d079fc19158c6490780ea942250247663012eeb41f12bf8111ff6840ecc62c220256b611baa5b0f2b49e2a1681cec0b2b87c96fe045161301618c9da571ab16631d96c04ad040cb8c2c3500aff4d204a2c6337995163e010251681199f43e921288ea816058f8056ce51c3b005335a84d7c220483988b50b4711cbc534a95c3c3f8281d6a0fe9e4aed70ec7a530b238c34739c508662390bd1aa75a0be3417a7da8964f112541d0409fd5498808fccc8207c688d3b4711ac925878881c1fe3a29ad40e4a96a1508a08791c2d4743e15074130f9bec92221e010b041110a80ab4720b0090f1f845ba39010570d1c647d2b510643a3307422571d49e820e822825a1919858490bf222626a874048f5b71a810a85f944888ecc44b8899858335f08bf85e44888c8083db511ccc07d251c64653e92eb72387f415e156888750b07390448d0a83b8d4ba4809586808828bcccae3d00a333d0b1c90424c2c0272449bc5e012b0d23)
(br 192
(k 9 17 0x1fca402ad4c4bc4084495c60094d5d1c7212801055580110a0c9472077b3f81182494c40e2a161a0f8549d074420143048e73c7d13a8201111cb295e790e817bc808e6d4160088a496a3897854571123800888a82b97e605844793a95c75222ff130f001111028e0b08a4841476582c8c2d20d99c809112ba0c9409a08311118c1239c4263132ba4854ab18c4c4472ffb010f1f56c644681f0eca816780a5b0359502222397c22922782d2e0501e0d65679fe46182a082d5021119b30581ce46598cc40e0a92022486fcc3aacad00a5e35961a461882be6470bc22471f48899585203b2c2a1a1087802b31882c8223422020b0f084462af26584706e5a3404cb1f118be47069f4462a00ad8c84711035259665c080f06b280f8d1ea4808020d2307c8d5feab522265752002f33140af81c290781e8e0391ca68283791f4015243e7d130f2b17c0e1cbfa9d060f0d69)
(br 184
(k 8 17 0x1041e535b04a451c1a19465412fa38347c7d068f4658ed56be63488f40e021f1047a0ecc61e7f010f81c25240defa8e491e8f8844c130560a095b06817ca740550644922d1487c340d47052444cb606848088802008f40e1a5b23037d81cc45f0b08907bf9c5867500948521ff25a0828c90fccc810292af866050f3b06fb3fa0ccc25810771af565ab0ec668311acb0f1d8cecc5f078847a2519a78030226091d)
(br 224
(k 6 12 0x133cbb405a11c8266f708c339298261941c11bda51c051d92596630d00a81248365463abd523542390682639111e81c6c09a39a48c3b17e422235b)
(br 104
(k 8 16 0x533015625e27414442d8bc222d9722414970299a48e438ac53a9218ac4921b3e904bc051135d6241392fe8151da24fefa8b044158bd507f179ce7b2c925fd25c6a03877076540c58b50f31a4902d2028e0d95f67f23f41c3ae663665488143ffb0c7ce4334ffa022d1ca5cca820da442f828bc1ab0cfe72972d0e46405247607b544f97d0d06c793b46d0492198be44028086cb53b4e8391b0547cc62203f542335f2fe8e2155d924fa111a6451c4f9130a61a98cbfa0a8a492021f050022a264582aa9248061c332d9fc33a9ab099c8088cd8c2a8d046ace40113c220704f92feb05864d6339050d23)
(k 9 21 0x199044114bc9d4cb148edce6fb049fc23318774e0743e395b4498c2629ad4724792770f617ebc82c320aa984882fe8e5b8cc32538cf9193f822661d390d5885e390942345b34327241470384a1a0a81f209c8da444622078bc8e07088ca0789872226fb1d05436070688c131d0344a1d11093b432a920866132103366414491875fd63be04cee6904513e6ed076cc3c07d383483c3f293875359a3803c150d4cfe83410a4537903a2504a5c92768e1d868051137f4a61317c7e774e13e54e0fa44863b11826a40392825763538b5ce4310d1505f04a4828f422028741ca9151c4e5ec20824ec52390442a810d7f0b082090720fc92dba8883a0e024463407123822203c5bbf4468888e0f1dad83fcd20497c7a11038bd24244552e69234d34e210f014be910d854ec0e3d1789847088681cb6151d8d2520d89c08810a84d1c7a0d04cb40e29cb952d40e3d0885f12828f4861a02ad4c3110f07c5a71278947a0a87a989207a7a741a10dee9ea7c503d4dfc0ec1524055389276f27f1c92e1c8147b3ff0a44443486166648829d7b3048c402d6d8272a94720c3c0541024fe4ea9c2215472308d223b02282470f131a472088a43c660b8b07c865910afb8b089c82f0d89826296498cb6d50d8e444398d1122fdc990ccc3c656787faa1b014ca3f9144869968d14976720887322090d1294c8c03e341a812f0bc7f4e0981f2c9137e40e8d6311c1a765b24c43498682ccd2464d50141fb2f278fe1feb158622028f28961a0c72225fb3b101)))))))

private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000001000000008404004000000000000000000000001, 0x4554545500055d5049400000400000000000000000000) :=
(br 184
(k 8 15 0xbe0b804441ef5918ec1b87c042af5506023b0fa4833010b92429538dc3e1b96cb90c440e0b9aa6e07230d0a41a0b8338f0d11738be47804175f08f392a290b93fbe60a0f45c66260fd9e529d168ccec74170f9f41ffaac920cc045b2e4311038ab24a5c862246094025f65022860101c145c05419988f068b46662763b0e578ec654885c9200915072e431110822989e404456882605c34104e0c4341888e87848b18cc2e972a90c440e494d)
(k 9 19 0x17f55e0507f88c5cfa03802a9276f09f2cd209c1896bce540c45c9d8679a9011c83b275305816655e805661d9384f030601c2e628101f9de68305f73bcc0e02098ee0ecc9c1a17f82717ed261fdb7e0c2c078e4317906ca82d05a4740d1242e1305c1c0506075bf06165ff8c9955ea0c16b6191aa088c83c04728303d26169b0e0cf37888bcfa9a0d9be011c893b29a1184552170e1a0042f1482f9e541727093ce763b1e05c04ce830b43e55918cb2cd26589417ef056e7941009bec9273cca68301c0a090b13ad8e81e5b875108c9d2081f87aa4508202c3628c99e114028233be0bcc41e09e82c52f078bfc1d84f9a1c568351e0e1683fb0f907b1e0f12617dc781faad0d129883b07f9447f6163a62804188e42c1c22299e44a0147f9ad81ee5989e4093b79939b85b094714e87a866483ced6e022733886388089c30e2b0cce513cc3a99898a16b316ee5431d8e60c3915e013d1dc38c35f088f4de3c7403ae2c322c3837d59721808460fabcdf61b3845c924bd8962a2d45a311165c0405df5f154c21b3483c38492f8e8391d6a88a1d30c157c0f0e6f1e2703a1107a18217139830d02e008290c4472830043c01494d33))

private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000001000000008404000000004000000000000000001, 0x4554545500055d5049404000400000000000000000000) :=
(br 186
(k 9 19 0x1f4361998c2e22344561f108aa050f888b848cd1a8f87fb05c891305822454930452418b1f48958fa459d8bc2f27fc833a89538d45207fc112d5d9ea525624dd70e68ec8ac4104e4cdc640400b147fa2dc4f821f498cc2c0118b2e1fe90f1c8a5a4183284f51ec18762f458a50602420fa03e6dd0ac01a920c4f7b0e5eb050601df0055c8c311583b2b0128803ca009a4b64b1a42d054d1c0905d978202fd0b38cea254ed229cbcfe6e244bc1447179d98a3b04c090ffe6f3d171b8ec2c1301fb3d170b4ee0c9c08c4d57927f00e830b389260a03e43887d447ff0b20809786e414189c2f710dc145c76a646bd4363d1da0cfe523a0149de130aedd6cd470cd052d4482e89bb09c0a760b948e80291ef81f25b007f8b8ec5efff408a475fd0644829051d419a8221d01cdf6db4b104ae271996c433f8e8c12d8748c963303b8a9864942894841933faa4a283008acb4960b998fa5e8050c8b08828248b07fe29198087c360f95b10416832992c41904962d4312c520105111d0f)
(br 176
(k 7 16 0x11fb936181dbe844151235011846a2d2502a3b3fdbad5c43024052f194ec04747d0d4b41dbb0741c9c66168fa15178082a16c59245c412293c5b27e9d91a970570466ae56085a2b6130099325618ebf807f82a246a0b874876e098741fbc10cf95b87e48fd6e98a8bc125078cc1d07bfef82b01619448916b4409c9a08adba6761b144e218719)
(k 9 21 0x5a2f25cc22484517eacd050147712a7014c2a760f194e8fd0a48b1191623448a51fe2e0b9f516637b1a852812ad3b482e219f874279e854526a3241c7a3514976134b82e290a8050cc5c49c1448bf52283fe24b8ad828d42957053134e0763d2d07fc3d229261c145725a78fb4e3e24a2c5a4f30c1f225c4452ae69170b6690116bad1613232b16c099e8e8b6c13b0ffa12c0a3fd6452b7f02a3b14958c94e0b49e123b2b219043f9d8ce864e0d5123ae30a404670ecac02b6415eabc18b31d8c5ca435b4982a0aa5c76b61ff4eeb709a1ce2d20259b944ee34980457832109c8601348e8c221418522b0c808320ffa0c5fa568d24600adc565234838580f90bfd5a671d4153031ad5714b147987fb8705014c25b27e84305c109fa2d35010291ad6ab804015e93f4bfe01c52cd1a80b155b42122ad1091a1b85040eb081323431a801611a82a35437127a984f40a5a240bf624d720a5ab94e0c5b6f84fd05ab94d06758aa8683417f250a45db2a4c82295341864656784f160acaeca264b1f02e9243c589300b489968783a0443b1290d82771d5b13aa71db70b0784a90d9a3ab6b7530c8ae771d823228281f23b5b2b0a41e1183dba890b4420749f745f2860fa1d5713e44eb67605b6ea277138333)))

private theorem closed2_12 : ClosedState 0 238 (0x200004000000000000001000000008404000000000000000000000000001, 0x4554545500055d5049404000404000000000000000000) :=
(br 176
(k 8 18 0x1160ba45357a5b04c67f8df90aa7ed6c3e9247ecb221632a040f9192c0e454fd8680a550991c07e97607ec0ff0701d9470b8c041f91287f51c2c74118bfa454fd8269104c0fe1d9644051c2385816d130c1a3b02e1b0e07ed349fa004f7063c4b251d10e3a0b87402254fdadab80ba4592260fd9bc0bc9aec6f907f46291075961dce8e0083411874049faae04c470683a6ca8110763a17130041fb574711e0ef803804f63cfe0163a0e5b85c3eca22959440e9183a5f0888a1db7650100711c9eb8656f00a29c8696c1f22b91c2623876ec7d4584c554085435949618a88781701c6750a38ec788e26ad914260388a1fb35c3fa3a238748b4216239583ed15327)
(br 184
(k 9 20 0x6f65824742bc24765a92655f1192a6509202af488742444cb012920490c5202a2230e8463b65061cd4e84aac095f658ec5edc0240adf4088b2c462e0123b2d5f0bec98d1107a487d1107c887a5588b2e08469107c1e5f1080a3d6d9f4752223650743e0111c08efd07c1f28357a487fb378fc3105bd4ab24a05be7fb1f888bc39be2891b2cfa7b1f59689408e8380f0b158bfa1f925448f3484c5f098ee892932c2eab82872dd82763a1ddf4255d92c527f1d02504840683cac4e831bc1e821d1f0941373e086085894f4742906a091892651488c233483d221d1a44c1507c08550d491d82269118759a2f0e08e0c3a3f014863f118ed941190c54760f1f8744c133bf4461db2c8856252ff48a2284c07551dc3a48922315474263bcb1247e1d41a0e08620f3489476cd530241d69668941e048941e454eb3524158a9a44edc4fc89ce269098742f1e028e0f884260fb053fa0f002824de5627418b889f44233ab43e0793f44a0fb041e568ea26c89447b645c121a8cefed720e0a38ce35d101cee47c30790e163a094341606a0ca6826597a4ed11d230ac0f3ea38747a0b98ca4609298c8c0e029a169bd96211e8ca7632a18242bf25cacacf10c397c7b1e824ce048b876be12802c34193f4a39a0ed9fb4612284e8f050485ddafe3a20c021d138a45c096785f243151103c7a17048447d088fa482a09235b)
(br 190
(k 8 16 0xca020b1d1588f17245f47e058e898028f6fc82b0113e6043d99c2c560f2700e8597808ac4e4646a048d0d81c3a16270556480af42c4e070245efe461a09276510aa380880a0c01419181c2c378b8041796abd2446568f0966f110388c9c3412938ac1315046162f82098fa021d23ec1d510f015253183c2a41e1683133793a3834c14888e675483c0f18858b8c6013b07c80d23c7a0f3f7c2b0f89c2b139191efa3e8451e03fd1a91379dcac8f27470e84ef53437c84662ed08c3a4e0a81c4ea20545f1a0ac044f024f93244649074d28b249d8622b45978460b4589c559e15ea28b2b173fd81540e1a3caf41824927d07a88118089f26216078549ea4178540497271c9f8810b8052f1d8e844111501cd5b)
(br 208
(k 7 15 0x3b131380955df677068c7052a04c52af02602150df306461a45c763a09c8a38fe37b2c341520107e90c8c131d0b03a2e018f2981d131d834010f8347270118380801313f939451c8f0ce8f6f659386804918443691630744c948f6b8e744010682c62098c7228f8204ca28e1d0f07c8648b9459e1c8043d1c7d0d954d)
(br 214
(k 8 19 0x7155a41a255df63782ecb3e85f2d2231a55fe2fcad83481062d715a38388e0e8343d2fcb491a680cfd170704cdeca0391a3835a6dc08a68acd2810f61515a38385f1cadadd95dc041e8a48d1e1b0e81d48a3835dc5fe23e345613bd05c2a2f118de9ab7044461f008696e070b40e41918022f1ea044a629a161d5111c3e1b0692401130741d16ddd341ace2d88f4d06c98514788662134d010348e050e8028613777f0c63b6f008110e8b895472db4705354c4d204cafa490982d9e8051c1a4624ea4ee3a1631544762b0083d6f1daa446b608924a201348ec360c9c0aa047240be9256c36d10e800c5a3b4443028885147134d0f)
(k 9 21 0x8e0e20205470bfc829a2381fd005291de8807f90c0fa21a9b1e41d924c23c15b8708eea42595408fa3b54a68762f0fcfa23098ee05a4042ff025cd50a4c2f03fe7103f45c077b69010fea3859443b144d25514cad4d34bf8043d1d89f208cdeb600b4b3ec2c511bd165511adc1a39383a47053050f8749d1e3903d2e5624a042a0a98c1e5341938ca2d038bc725602044a43a150cade4e862bc531a110a8025612b6d10522f5b488df905ca4343a00804a44c48f861b2049202390d09958de810b82fc85849968b0b875a41a08605c91134a484c9c2d098a42da38349c3ccf079bd161d09de80d1f4787417e502b60d0e9384e1e0ede8bfd341c89c3424824448e0691c264e05f209110385a6f38f61f00802112b0e82c1205b483427820a73c1e15029011582c0a442ffd7c4fbcb1381e0d23596130261f760345ca44707010116f0483d027d5b0693a6ca8017d044ac3a0de4ec6cf02e63010ac1e47138f88802404ac1f87c442c3524261d4d5177))))))

private theorem closed2_13 : ClosedState 0 238 (0x200000000000040000001000000008404000000000000000000000000001, 0x40000000004554545500055d5049404000404000000000000000000) :=
(br 140
(k 7 13 0x208cdaa00f58c633066c6cf1f452243e39388aa711cad4b60d5e05592551709c030316348ecc615648ccd56c95c4e029102ecb2d64c58667e2605c74561ffa2c6606c091c0f8e8b466db132f1ea3a0f8021dab6f8680f906c342e639709f906e789702d10f83a0b2d14c6d068653a240ad11311)
(br 139
(k 9 20 0xb25aa1d318280e8691dfd9264a4a7412e7854241ec3b243f64e781a291ecb83a209ba3afec92482d58b82e05c921a120bfdea7d1e8462d42c1ff558a4c202168f4f6839a450575ec789c022e3a0adb910341de3cd4773fc489caa06812b5550744e6a5a2e112c9ab17488068bb3d548e5a460345c3a3d1f05387171b067921767a4a18fa1b66a551d1551246198d91e4721c7a2ecf0e8fa18074881d0d23e48ef9e298acf43d271709122db2d630fa273ba250c1212c358d26342511e27b70d07441804c2cd488f43a1a17f83a49a907492365a1f090bf9139843417069e8c7ea2f47a0681c745c3e06b3404252a29050243a29ab6f0f43e330a9126a8243202910f48c2e1a67823289881c2cae7a82d118040e1fb449e9544e33c2fc94c1cf5bc5c74dc871baa466199180c8baa8087c2a44867bb118460f9029e8e898337f0c80917313752a4100adecf5480a38fe1905cc60daa82e5204864a6050131054026348a3bb8024332402bd118aa8e2ed11d0059e8eb545c6615375b)
(br 142
(k 9 21 0xab7a1ffc046eaf4081fb008bc8e8131068b53506c784118b486352070626f9c10d2ad4718a3f7c2ff02fb072580e03a4c78078f0d3707c95a2a8118297a09b92a3b014766e03ff8c1303fdfc046ff80e5e3b8f0bc9404c1fb67d8c4ffe1dc156a523b16c33f4fa631a007044c17098bf4c1718f11a3d0711a17070fd8ecdc084762907f80ab42fb550aa5a348dd3a0253413052a03f783bf068e1481c6b83c785e17a4c031e25310d02e1485cdf60204c47052314978a20f021601f22dd70ee176592461133ff8891707f8291a9886794829051e0469608c41c2c1e81cc5fc219a81c01ea4b60ec2f1b2a0ab720a383e8d6f92a0e1b1e04c050723c78e6f7648f238df94028526704c5fa3d478f5e8372f504154e1b8720ff904ee5e958fd7d12ac2388c0ea207c89992536891c17c84c0b2594c251e00e8abc13473d1712c490b80f913473b04b1708c2bfc2d1e2e0e7a1d8761fb28a388e3bd1372719e520906a04260528f1ec3418870704e08de1a2e05c268e0d3b08c1e91c5c890d073757)
(k 9 19 0xbf3223706866cf19f1a913798c6e87d508d17c814cd9e635b1bd0633c6f1a3339066c6cf531f0c9637b19f0219a71b808aecf3196c318a6340553968e028c9470149caeaf6303848690150e3733012f0025e270042fb4382aefd0b0c1cae0a468561b07090a30e0903a0dbe354bdbf1e72ab007d52bc68847a6e46a45960540a09876490e0991658cd8c289c95609df2b81fb6f9bf2c92b81ff8b98ef61dbc0521b250f120baa41cb4a44fa0f9192524e1bcbc1c2934c081aae028e0f5268302404360e0a84e0289c3f56fe1584a3ad9186215f61529977a200a55dc5c1c5b1a88446150f8de1ff8464e01fb15872089ef58243854dc2f1489c2ab61ecc207c86405121510aa8bb2c912dbb823cb1bc0a3c5817c9bdaa011f48837011543e89168dec901178b02e1234b18ccae00c488b390f45fbede460a804778b049f8986e0e464623b9bcac32d22022b7733005541f48c08409b8ac670f1e5e57138de952aa044e2ae08941dc6a4446a91381a510ef4704270178d48e0f3aaa241f6340f9c112b19be1c46a0404011f4889ddc1f1d876aa28a3c0e2f2bfddccc6aa465c0ffc265522808031e3206955221f319594251270be04de6e109dcde3e85fea2158dc373e94457821591808cd5d1c950bfca233004128b775b49))))

private theorem closed2_14 : ClosedState 0 238 (0x200000000000000000001004000008404000000000000000000000000001, 0x40000000404554545500055d5049404000404000000000000000000) :=
(br 176
(k 8 14 0x57064049201d94551b6f50107aba48ca0f408880207ec45bc7f0495447811021fb11204010f139543e930faa088b402330396a0730c0257184cd0c771e5686ab58f209c8044660296988081c2c013918412f0c8622de19c48c26ab501fb278866662189681c2e3e1c743d5b8513d448be7e2232a059e3d3e877d80a48f88900c791e7649893d78f209c85a070bc140b2b9d80d4ffe4fd78f209cc38e87d471790a29aa072741d073543a8f1aa1d01075bdc4bc08c381fb378e81ce63417c784967956351e07408595c4ed2379083e4e954744e393d23)
(br 157
(k 8 13 0x2e91238920c8ac7f9139261c8e0a124de8e0701c75b64084fb44829bcfe029f446ac648fc5c173ea44446f4883874255c12804052f8729f7400a9cd52f038280f92b89c92131e0059e270902875fc17eb95c4eab836911c0a0100e2f0ec78946f018712427b7009922499466511388c38716d8b8481d5c0825ae23d2aad63c551ec19923d03187012f11e9c2c0daa9fc3a0ed2860022f15c782d0655dbc380f91ae5e4702d2f010b870ceac0091c57e82f9c1f2324040f0e1d056939)
(k 9 18 0x2e210d982b711074224883efa1d7732d227d03e43a928f1f4220f47c4247d8751fa6a85c3a1f6d8f52407f842cc21fe401c91ff4aa498f15ebc3828021f484360143c1b0cfe1d003fc7c7a23421261c3a51833053aa702874042c7d2499e3eb782c363a37a34063d0c5bb946fd05bbb0c18d24877d0ed9c1849970e870bbdb87f46b97ddc7707f43fb37c96982524387f632027293c1d72b082e7b3f97c5e5a3183efa3e8e86f7c571e7273a1d9a47094164105625094aaad3f20f4384a0f9d5108d37a8b9c14ca325951c76091e8fa6498c3fe8a8299291638fc2b48b19f42444040284425290942243079681c2c6503b6c1ef39fc116bb9e1d2a0a0b9dc780e0f3f81e770612c440e123a0e83bc1066020f03cbe3b0eca024051e21a083cf5af170247b963e0be52ab7438ec12418247a3a420891caa088c6be244256a0adb5104556b72183d0e6ab2a55ce04866fa15e48ec0921db94e11e710c76090f0568f2fec39b68a5a629af064512f064547190103ebb848ee348d1db180211431e8f832510245d4e7f1e90a4ab8165a9550eabd5095d54899838ad754ccca41a8c69791a5709078332f005060cc04bcae0907ea9448432aac12335f1f04a0f6eb2805433300f5702b28cdfc038582a96b2b2c1677060910233d74a9027f0a4bf616ad209c8e8411d0a70b17c682d0e53a5e166610e16668165011aaa94a85a332f048086e3c4e0121fd55f57490ae488087c2c7215ccbab1e514769)))

private theorem closed2_15 : ClosedState 0 238 (0x200000000000000000001000000008404000000000000000000000000001, 0x40000000404554545540055d5049404000404000000000000000000) :=
(br 176
(k 9 19 0x660103f203f65e329d8087a931d9385abb250b062160589427338e46e8149c2d6c832637fbf8890b16d1200a397b5b0c624cc1eadadc764546858d64c072d80c7823542621602331bc6f24ad83bc90fd81fe0865fb330382f1e9887ec0ff0b8f28e18eb3789242b60f412b717618cc7d0449e19bd904f4bf1e13cb496763a13f6d507ad89c3a3e01d8276228a8641e020feaa894f05f20b8383b1719328cedc1e26ae49a84048b8bc093b0a808621e0bfa9d10a0842e1318cb227084235c730eb8cb420e9d8086a73c61c8823193bd037edd8e46a4517d8841d09bac0283a74dfe6210dc20b421d8fc0e1522b292876a0e1af4ac1ac98749ce33d8d475808743f20fe8fff2f81fb0540c98070101c5a3b422b13c782213078aa07a870d26726a9f44985c720b488225f91304f542f1d83d248a5fb0109f93ea2c54763e2724d8a6f009128122a2caa922721190ec3e87fe17679d8e83a1145248760f0387a3b158945c4c09915057a27195787008aaa24669e0fd8585f1a85ab82fc85864de3311e011d0222e1df5130041eae01c322e6335d1ff0be4c61f1307fdb822631c47691130763ad54898f241f4887594d533fc03fc545e3b07898c8de004c42a8f3fd8647e0f578708bf52b93f62e6aa2ca119fe32573fd81783c64bf6253f87e7df)
(br 190
(k 9 18 0x76484e7a33d1656499c8a8025e1f5163ff0f0aa9d171dfa1ff9f5022447fe0282ee20e9202279508c5f90e86f1d804ac40a3402cf3b4308cdecf1944603567fb27c8a6250780ff0020f6483f6ca0948a05f416b18e41e174905ec6170aabc8cad441d118bf20590c6537d59fec1e45844463ff08cefd07ed2a07f9bd162fc8745ef4118951ffa4446031a079541222cb43eaf3103a150b1582a222301046162bbd170fa17088bc4602491563993bd00582232495b282f4911a880e150788c9ea4459789c1e01c22bb118589c54fc186768f1ebec681a8bca6123b010721d078b1701cfb9e0e8051e4e05c763a270794d1e2b45c088feb55959ec603d223b01476271d010530944808ac5c3b079aa561d939aac6171f09c27633f130bc7fd03fe3d0710901459799c20404bc823d5ee4858afb1c8f4ac3d272369244096187fe0fd93a07fe120701171d14cfc46328ff6916780173a3d063a3f171949f915118c9650f0cd3b07abc46163e8f845256c130ab48898a81513170105c8d0b85f23d130542eca3e03f2d173e87a489242026be8115230e80147a2474b60ba482e653e8ffcef045b00a07418e8ac2a0eaa8b86fb0fbd57)
(br 208
(k 6 11 0xee005922e139d8cda419c1904020b826011d876335577d9eac91d8cc3f65ff570843a0e5429304f926f3e876ce0d451e0941f06c320a3c029557b7)
(br 184
(k 8 17 0x1e1997a694107f6a540f4244e223b2f8fd6c0bf4becb014056cf0904a63c0fd81fb5394e86522717c8f1ee2704b609170b0ce175394e897f25041c1339032ab6130bfe3c2ffe19d8c33f82d12d1c133013ecb622dff4323c245253a24b54b3b831d03d2a6785c1dc697c66923e82476056fe0fe85a989c1e5ff07a932ab61d1f224260922426edb705d6c8c2504a820a3b048aa09028ccfe0cb5b3b650b938e841c1198091d9692ccfd5b4911908ab0485c3a520f0980f8d29c1e170a8282e1507924241f5a8cafa0719fa9276b63e8520f090aaac0648a1e921511875c4761d8c91186454d36e0f131943b03b3d96291df5c101)
(br 192
(k 7 14 0x1f11acb17caac011587dbc330ac4ede07f88856920098cc291095b09809149194c4e3783c26098c47cfa15a242646661c8de3e3307c2e2209c56897f009181e9208a44ee1f4df66c3835788c256c1f2119a40950d6706052999b0c82011d0ee4e244cc2e20d862b7d04a3a2f07c082596176f0740b83e4ad256e543919)
(br 200
(k 7 16 0x2c9a0c07e5767293095b2a8cc13ad8e87f1884e421d5b73bb808c72fe550504c987c8b108251eeeb71983919c78e82b022720b07c8756e0cff215adc3a822d8cc8f1f44eb6ee3bc187f1383e466832343)
(br 188
(k 8 16 0x2f83a178d074ca63679f41c0463271982f31994044ea90bc4e3a77130e213d519958292b4989c091489c0407138e91886ad1de4c3b2ff8951e0741d17e5ab028b2a89ca4669f542310b652359e3b3e83809042fe824ee11f3d6029104edd170fc59587f199685627ab00839011584802091d235b15652810492aab048761d2fcbe86548b3c1c4085c2c9c397a95c5805d7cfa13cb4ec4e023a260488d0b81c4e02091d23c1)
(k 9 19 0x122271c8422709c76dc12fa807c99f693d10385db083fe438f27d09cb34b33355f2a1095427217c762e119259431cba9057e82b2924120bf726a1609cbb8e28103fe9be4c457fcad48bfa05d162f953b9c83e42c1e1180fa05bccafa148888c2e1fb17e40e98df48a23cb025c92a80ff4691f6fefa170f8fb9617e4160f93b0cc420787c2e2307c85501042168f771182e331d1fc3a0cc7c021d7753051bd1677563280fbad11020512b44cc4194ccd02cb3b0b81c740b1294c44ab23ec8d0c9c1733c667d1c4fa0227952ac0ff05cbf352026a48c2bfc0f521181ce5242300a08660473c92cb03fcbfa01cc6248922f9650513a15c925cc26365ab00f165e0ffd4231488480bb9588d31938851e204a63b1299b2c0664f17c8a43d299db78fe54148fc0f024f3909f6131e411d118461f3b88111e58cd23520f917f81107e89c7f41b947f1e85444cc82254ccc6cb328c20b4ac1824278b209083f07f90207eca4293183b784fc9481f2cab498c48b55650107a66499d8943b1e8ca12e593ed4c0147255290885276162701033409d93ec123983208e87663458e596378ed943319ffca4105c189c0b2b60cbec31cb44823a4098ccf29608767722c3aaaca138aaca07196372c041f20a46756090ab27dbf8259e0497e41f2464f95b))))))))

private theorem closed2 : ClosedState 0 238 (0x200000000000000000001000000008404000000000000000000000000001, 0x154100000055d5048000000000000000000000000000) :=
(br 82
(br 152
(k 9 20 0x1b88a61ad69a8c538af127116838441175b32fc6ff3ab74350c5d69fa6014ff2dd3a8d4e24580a09112498d9808d35f8beca221c449237312b07a11ad0460e11b30314f9a62d04894f766ae951b8880801448610516ec85a47e9f4460e6237f9586804d9888e80916c9b75460d01f4cd308a221d34d6e3d04e24e27f924822ea089fe4c9c89b1b383034e407ecb69f4488a0c18c440e25aa6c4b6499336dda170396c2596c47155c0bf47f635158b70e5f9ec6a6e0f906c769fc148623be0985ccb071d03b4b578846a7f924c184b1fa253a22350381fec1e2c050485d062b113e9fe41a889f46f0de2a18dc6f49d32710e37d35b88c9227c1da2311b958743664308c22e75571f40296e5bb222772b4ca0c1d55cf2309e6244437e6a7e65063a8228c7a650033e0951ee95a4d5a01c142b828480e766c9cd986ff16a0874115bc364486e7c443a0d990891199055060db45700ad566390e8967d1f84993369b87e87390266d571ca18afbe0292c766405418e53c4696efc6e6d26474865a448f618d2c1ff995682831cca5ad65c3ccca18e456098e489990acc5b67cea095e4951b9144a13438755c6d1b46202bdfcd5e7cea83410f)
(br 150
(k 9 21 0x4110464f23298682214f95c1da9c4c6538a181474361644844f60c8b4933e0145a22ae07e180d112f8643d1780b120fc3410d57a6916826110222f9534cfe18d86e695881c122f02c625f9f01fb11038255c8cdd05812588c47a46588244c089882e2c4ff85fd3fd834ce93862e560e83a9f25d42c72fd6c99dd66725880d58e19b8c1a1468168695cb8a4446c9a93cf40d08fd111c476090f1c8c84fafb893ebf05b102609d53dc52310fe8655ecc4a878ac2b27e8640ff84c1201413863f6101f207b083fe299711364567a822b86efa539141fd111ce65049c4860d35278e4f463a9cc4024c4de85662a0342a22c23b18257112f94805328dc44737e16099c48202229519f2b80a9b7e0e022d5ee34bc9be2b86cbfe161e04dc57a652b804ac6906d18e273060884c1e697680f0681b17cb567cbfa232b02d3e05f3ce4d1345de4111906422390c6be6a4605f616618c82e1f0f410d2de896e934ce0fbb5cf3e566e044612f8d47a2f91f07e355f348248c4b4f8eab89a9f044242b26a7c4c0d3b2f4e60e640d84402561ed9944ae024225f18ef4dc561d0dc0401bf06e9fb2b84c3ae21631863589b95cae645f07f46f0f98c461b2ba3b9)
closed2_0))
(br 162
(br 88
(k 9 19 0xd2258a444761f4220fb119cc1117e88664290388436668fc363fd8ff21fed240fd3a8d4539d4ce8ece241b039ec2b2ba7ec071fe8ed4606c466434675d81fecd3d8564fd038421f07c564fd6681c5fa130080fb00fbed10955248b39fa96b9a2881fa199cfd4df21351d9a387e491f4453219813eacf098760d30ccdc6be2baed1c4a027a84c2a3d9f452223e1f5624e371e2597d12070c91d2a7341224760d2a81c14954cce6154cc1a23324c824761f089386625476b84c838462499736ba08220d01aae730cd1c26872fb08536a278f1d2ccfe50a34c6ed518d88c0fb05507e99a8d7c00b7c261f5b865bcfa22258013b4b65108d9b5c1f64e086b48203ec1fd12a8ab85503edda57229fdcaa2561917c1f8d0ecae257d1543e262333470335ab1826bc564b0ac360e3d8049f90e41c565757be822921dc44ae0723884fa320448f2e410440e251ca1918688a03f656cb07d89489669ecfe8f33106d4333e2a91482011bc9dcc2f92c0e1a730d41a415513896763a9e53884362315474821f3991ca104d8c1d0f806cc7d398743f65a8642695978f0568e1549834038ea2ccc632a8951e06958248c9610b143632734f2f)
closed2_1)
(br 152
closed2_2
(br 148
closed2_3
(br 158
closed2_4
(br 108
closed2_5
(br 106
closed2_6
(br 150
closed2_7
(br 154
closed2_8
(br 178
closed2_9
(br 174
(k 7 14 0x4584c420100a199a58c3d4398c7e7dbb010928b017b070041ebd9fc0a43331b8022317004b6331f148880207c9dc0b18805330107c6c86221e390ab5384704946641b4827d99e5a4222feab83e1710842463b5b0098ffd526aaa42eca33310105af506570f75)
(br 98
closed2_10
(br 74
closed2_11
(br 218
closed2_12
(br 186
closed2_13
(br 146
closed2_14
closed2_15))))))))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, true), (172, false), (170, false), (168, false), (166, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, true), (172, false), (170, false), (168, false), (166, false), (160, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, true), (172, false), (170, false), (168, false), (166, false), (160, false), (156, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3.result
