import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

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
def choices : Nat := 0xedece9e7dcb4acaa88868482807f7e7c7b7a787672716f6e66613b371b130b09080503020100ebe3e119110d0706150fddd9d12f1de5e62d2704e21733ea230edf1fdbd5d30a310ce829de2b2521cb1c14e41a12d7a810163fcfc31e26533528c9cda6c120c7e0da9c413d39223218c545ad24302ebdd6d8344b3ab5bb4aa043d0d2c62c2a49bfd4c89eceb144384799b64636b38cbcca67c06b4c623e69ba4d9acc56be4051a2b23cafc255a5b7919f4eae5b6c5f6d94b9c496b88f4f42735a5965638da35d52a78eab50988ba17d48649058b057a48a876a54858377a9759b97799381925e749d6068705c9589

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000014000000040008404000000000000000000000000001, 0x55d5048000000000000000000000000000) :=
(br 156
(k 9 19 0x3e829168f42c14e0b15cc3e1e9d82877b7013b9519dc1ca479949142c76ae00e522346665296582ee429915703d0aa28dedc3d23ed6e5232b4828d80b1e948b56691fe03398160795291dab86902019cdcea31bb04ae3d0500eae5f97e191ba6852a334bb828d80512ca868880e9501ed444cc8f42266594a36a1b05408ca460a83436fbbe28da23181c1b693bb44143e2186ccca403208df0503836430195cf48c0312b7c82da226a132b56d7186b56064502f9dd6c3e8619031dcfc071e82c444ad616cd20e451dc7e86336f91a848d06a09080582ea80e05118f2e4071ab0cccd25f1720e1a05b0c07291d88b0705110320a0f34ea822d1b70172dbc8f01bb929228f41a4ccf8325cb542c7a0ff2e5aa458d16e8ad2110501532deab0148f4450c360a014a5bc8a6a1cc46ca411a86f7c4c9f42a21df37aac8a762ff)
(br 160
(k 8 15 0xb9ec42570427b170dc789a7303613890ff432520a119ec0b0e4b05402508a45917288c8d436fa0295c824b3e884c47d15d0e1195194851e1a3b86c9a015ec621b0b2e86213371e8d51405128228f028a23f2cbe8b81290a3c0a2e150d228ca367676a3466b50bf423064260a7b170d91e2a094e2ca1b1abe93e25427da17e833ef0d7feab9f110d35e1c23389ec71130e2cafa1948426570d1f50237de4507)
(br 176
(k 8 17 0x4f9ddd21dce206151dcba0ba11a5cc6b099bc1b72895b446af06469b4628387c0c4319885bd0405378261b0799803633892c554c064bad28d1e91c1df4a4db36d1a470737c38098ae3638afcaea653463140c5ff0987dce69c3175867a78a040336904d259832054dbc44f1298190d92db422872cc1802d22ff11e07488840ce304db4b22709c554cd21a41df59c03fd82e7052381e47c9a532ce0745)
(br 152
(k 7 16 0x7d2751a4d20db46c9513238427b37027789b55ce60a3723813bdae43c8e3fd0ae1eed890cd72de0594c419f46c0c056882c069a73d59904d81133eb38ae6f628dc8123e6340b7b8ecbb6d816d6137b0f0198916134a91cde029ecd613ed078fa5b4a91c0a02b89bc8307fda24dd59925516bf3784d9c6f3584c134e85c141e3b3119)
(br 112
(k 9 20 0x6f1281a8f07f8583c8eab1ec7b0f34bcc1b6f2900ac30b0421b293db0c3e640d85946b98d239a4d61f4cad119dc975460db94329cdf764bf6470f61ed2539a0c91d860f5c84e430644aa64137834a45fa1044a07f91c6c41105940ff558548e06691b306172acd27b3787868171fb607150b28546e0c27d95c250c9eca5ca1a06878348d94a1dac653483cc32686ca50efa3785c426b41ef0e90561c59745201b6d9a2561d184a410fa36415707f51fe6134de361915f2c210b85fa064e242cf0bf3e199ec33785e3c2c44c53281fb40815a48e03f502c3156814682c58f52a6f0588810c9fee90500d5e0c8d0220bb200c14de2fd20c4eaea7320147ac3115cc78980d8285403953d8ae053db3e405e90b89fb1286806de3291cde4706087d23623810164115d966f1282e0e8de61087c7610894ca810bf3e191c8304c34f444131193a250a8597411c6c325213379740cd27b9906c1e00bd864204ae16222b94e1811410cb98e2085947a03008542c2e0f257d0c33d0288ae63fb43b03fcae374e2099bec454257a33cc1fd02ae70c016e4a42bafe8c2127ec2f8622162ac144a37d304c4e01059c4f413f57f2f73e01a4708898863d06cf04d4ccf7d3481a813cc64f60f9f67)
(k 9 19 0x145439600c1a594123c820d251644a1180c0a0d47db06c9a3c4af064d0cd4db441b880c34be5200d8baebb1c4423329a3c1a4a18c9465ca08d04320692c961c266201884820d934a6310844d4eedc3825dd00ca8b82e4d3300251330d110b20c3982afc1a41ab94b54230ac791e058162f93d8a40c8f0d37c3902573798819219ec0a015f41bde6e1b80217416580a7b284660c330d0e67b05259f55ca4238dc142e0b834de69330ae731fec4e0a0d37dc8068f349bd2cc400b05ed87abda20c0b3211c6e36690d2863d8cae40c332b86948f7aa12c8d039900a810312eb8f6d26235c5282992586f83030a4353f0fb61e07ecde311068f258470080dbab1b9459eca4336e80c45bc8f23c5cae05dbcccc42c10dd2ef1a56fb50f6e02c84256303c16b66bc7989b9d80ded0032cc78092d0623c4fb031906858310b1b91fba106da16590a8086266298c4a4017d06878023f03fa8f0f8c40cca693b6701a3120a6469b3814570d03259a43c23562b8af1fd0146e3bd30af6e7b00b6fb70eab03b2703068cce54b6719d74b911974ce4b293d))))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000014000000000008404000000000000000000000000001, 0x1000455d5048000000000000000000000000000) :=
(br 156
(br 166
(k 6 12 0xf6585c0b94a6c56120b90cdc5a2050c142b815a69b2d0b83936097506519a8cea9e2b79948fcd70bfcd7430b38c52b54ca6c3625076f)
(k 9 22 0xcd6e1f0667323ec465a561703e2e3500e120f0583f9e3f57264333b8542220f684a2489350ff63d0883e111ef6b58dc1f1481c6e3d059c66bb20a862b8ff6350224f039c55c6e4a5ea8594561a1e93c9b430b8863f0f84c2e66108da55a34df2e52d0a8683f1c4fa1f77430ff67d08c065a150d0506a23433b0d51dd2b4c5a9b3d0f0437e278284c02db84537a602a24a110b69ac2dddc15423d5f8774cb4dc07c84152ff4437e190a43c21174307f24307806650983d5ccf48886fcb4651d04c1f1bfa296eafc3a5a15036462c1e0a5f82409244a46c090d4d9f838448fc35361f091b83d02170e9283d1f028061a408740a6e05d3c52110c87495d5a43f0240e0253c65348c86a0709adcd37e4ff11948d54f35cd20a9b8b1953613255b418cd4242ff08a6f4c710446fbd7046f48c2c5f1e6be6d0b1a9a40b1a82b09690505652d314712bb11ae4522b1366c2ccc0f85888d21984a78da03108693217fc5873ebbcc3b16028242346b9072d012072dc1207cb2127101e9e18442c27b6aec19a8cd4136e5a8875c199a8249bd96bb3e4a47103918dad24a063050914d18137210a7810a782c24224aeade1452a15055293c6e1b81cf402e9a6446111b85886372784aea1290c6e23110d0c308cca542ceacb6f8f0425a1dc242e00c3eee0f0a82956c114824ed0c09279d4641e8a50c1c4a05fab9b747a2c9e4c85fa523a82c6a3682968952a076fc906416717181a01adc0e523b9c5124ccf9331e1644ad446ea9b25df))
(br 160
(k 7 12 0x3a0100415022e678238a1902e46897883c0432848ac789c05128042e128021280412034f1113c7ba8bd0b84fb6284e241fe964be157d2244a5f8f0b094268f751d5740500cca1d0083ceb3e8f19084ba8fab4b)
(br 162
(k 9 22 0xbb0cab0510c5f0d9b4cf5e096e4239a16369dad74f8445c0ad26d8463101864590c8fc3419532528d864e0117fe6d02e269f2732804ced2658164f875599c199f0dc4d2d92ea15cb60ca1bd8c1279d21f0b83fdee6450bc4ca418307f46d0880c59e51dc64820200868a101188b4dd2d9c7a5029602463024a10e031287ed1c2d11988249d0f88a8869a3f45612010940265232588e513b9ec1925710c64a092eb4c445c2c2303fdaf858b516b355e57ca8598a1cd2114301a5f0b010508c22130ae094384457118476c2c95d5bc6f258dcd940a0c024494c26270691882cd13b255f0e2589f8cae67be8559c579bcea67032b88c670d0ae5802e316cea96c943d58024b65aada49d5b82c0b2eb4c9e750111c164a2209c146912a392cc43c65a1c22021e92c944eab2ed280b71894d296110118573c1a3ff8fc944c4eea87350440a8b89c0a62088781e3d0583686354b036670c9042c0f08d1217e502c8e82059d4440412de7610c5aca1109c1a5710d9412253d1169fb2d809437722c645eab832a209130dfe13899e8221ed206225b9458458616136f07)
(br 192
(k 8 18 0x18c271280c029b8309c4a29319dc02471bde97a2301a2418896f54c15018c4367c17b324e01088281a0f8349d360135d9024229b2d0325a3f1385447d93c22bf658144c8e2bcd83215cbf62786618041204852090510c0283811331c6443160cae97e293d015650086a5232f66184e7609838260a5d3115cf31ba9433c303826f6523101a2b09807ccf43da42948e0fd87a8c9e528b01eaeea5d4b)
(br 108
(k 9 17 0x3a0ca98a6770b0645a0b87ffe26e93cf40396408c76c1f6d82c2965808949ede02e25633b8444c2d088240913648c3e546cd858dc04b793d924bcb01e050fd84c3d11238df6f640b02a9b0b4b5d13c169bd752c3ff670b41f031183f36010a9ce0295e8c830faf42ac61288ec9a82608cfc261f20684339607536813723ed80ffed424fa236d8ae6f1102446296191dce624a4d936c7359b82396130106e4f132048129188872c1ff98e131d2b8876c9c27da049b0421b3f0ca84a5021f2d26c06177047a52810104a02098313c608284a6c211f0260c9cd407c658e5a0c85927109a8092d9da40f84a1a120117a0615001150192889ab6c033285d27844fa6a02d24b03202078a52d9c3ff19cc67c18858a412350b83247f841230c83c8e03018305a4283008f12d0318e286a2d1224a0f0d84a0f0de585247db2320411db09f68141844d40c29408040901939081e093169d7)
(k 9 18 0x21729b43190c8c429b01046a14f2ea584f0096b9465008cb385c290461101673b0ca321b07d6e860b87d860b81fe239b08b4c296988d3c94249b0664ff1ffc3b2b21948eb1d95b9c2bc17b0ac02ba15c5a3809012431fe8453c8e1aae94a2c141ff814ae2b8a4ba3780c643f2041a7d26df864d50c269945203e307451350ffc649b085367e365a1f86437220a227cc4b18dc2e9a82fd368ffcf632020123a3ff1ab241d1b11939cae33689fdf31a8222977488b47d6480235bf3d8c80082974f6652bbb8647fed627ed3a0961a440b8ffc2703e54c1b7e5a80c463a286fcfc4341875940208601e71bf444121468b114f296982898382726c4ea2831cc5209d4774273704c445c240ac3ff088b84814959290c431ff9b84ece76358126f2b26452260a2ebcc26014ae267b61974a41cc40eccd3a051b6510102ae8565d6586605b72907426050ac421d1681577b450ae8cc27868e0705200942152912c020b6e02e9a942b98edc52d179a19a9a63743ffa5636881a6b4da9412d28148caf2c0ec9fb4ad314838d1292ca6c022d05c02c14db57cda6ba7a1d90c8ef760982cb12cc8a5aa0718bd80302b58034c8f452a52102a18522fd75869d69888ac1ff814560d0301dccb4d32d8a421038144407316d00d3643528c4529623ec2b5294881770c9cc0c224a53370f0021740a194cce5cb3c2e3f5e874020507014ce120f605ed0933823430f89c2ea10e84c2f45502ca13194887b1b09bb87b1910c4c7a020e1e9754a0ffc0f0257034d42b16e7a6a076a80e221ff8086a4a1ed20d48f6e20d7a1d0985edc52164f4b9f))))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000010400000100008404000000000000000000000000001, 0x40000000055d5048000000000000000000000000000) :=
(br 186
(k 7 17 0x73399472fa2183e4394d094ce37830e40c4d1b81c064e5ec7a1232b395af7244cacf7b9b01c6c2e0387d360fa480f91731094b6010b8623efb0213876cd13ec620e1488c5b1bbc8c22fd738495a3d03cb24ece3a1c8f4120e8953f6208941d5a12a6ab86ea5039741407fb540e171bb9c7d1d80c2e072050a0272a51eca8da1fc902927f9)
(k 9 22 0x640607fc041c279aabc0e7a17e65cf56abcf5821707ae8033d30c7aa55386c1c27f802ba1e39c1fd529a9d82d8040e1fd3d60bdcd95e176b9886f935a05167b1af1662074f41f917f44417ea6cf6315d372286d354581fa45164813bfc4c6b9e318b4ae53409964427c8024541ecb5eb59c0e87caf163d03902010e9160cc0aa70fc9e85b13a84f516af5ecb130750253d78ccc2114f3784809025ff21258c4e5d230d41227cb697c6e023d9bc5c6584c247aa52e828264948b3948a51d9ed8586065a46902e88462c6aaeb0d4e05279b4f634814f7b2af294ba225795eba7bf7124220ffed0c62d6924cd8bf3dae814d2076fd0acb3d94820cef681c1fe42b2c0f366e03a021f1d9481c2903ef61d0103cd8015b1b95c1b054f0910a1d9b528696ca54271d8b070fa1d291f6701fef7028499b34985eef6af124ca69074dcb20f5d45790a6012c84e0969131d8af0138852135793d284e5909ebd746709c091f9b2e865190f9d82f9640c2ec218a82021714ab586272af605cdc767705c76b218cec597b2f8b2075d28422193b97ca4592fd6808692950864ee952c93c282f938f8e208e1849613d975a23127072291228bd8a44162a1848ed5c0348a04fa2fc82c6270105fa696b84d3414cda94ecd4e40b9f4f2a506d7c3f9af29c03409c55e133d8529c3e0f8498456b38a25f19ad4245f7d185c55e438969417113d1d00222d7048697384a94f4148b02b788a7d1c89c364043c36452bc2e6e3a16822711cb487f30229c05bc0aba7f9))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000010400000000008404000000000000000000000000001, 0x50051001055d5048000000000000000000000000000) :=
(br 144
(br 112
(k 8 18 0x2ca12d0c8822ba3c540149104cc3f1685432cac6134353606808543fe528bf66e2e86453328541ff61cd194ee414d8fd1e1200d4c5305cde1ff27cb8c19208547e0b9b104ef4a1480316373d9163714b3ed771c15169bc89034de0327c8dc4fda45422300e18597a41718cdd8d2374083f0ca849ead8f2b968692499614ae0c3616327c28b4ae4f91be68244c2983512161b40d3fc60c84c0995d84ba4167d969885694d849e15850c207e819a4872d7b284e21557057bf0ac59ec62ba43854131ed6018351e1f81f24147968d805805861d3e5d04c9e5d52846f70202ec24f2e948fc0fa95846e7b3161c28821221641950300d448704ce37eb503504b55c578f27)
(br 133
(k 7 16 0xc32b8ee69351869fb372043f594480fb0198ed2592d9b88c16c2f944eab0dec7e350918d0a5db3e24093f490c6192887f5aa791a4bf125202488fc2933fcea00c46412cba8a70c2b2c9457a3f529a8461f900406411f84a7868030117fd345ea3cea168ff5045320883220d07c93489348a4047c23c152f8183e7707c8058c0fb388b51bf40ca6543186c4c9a5ff11e7e018917)
(br 135
(k 8 16 0x2447e018446d01a896d42ad291d41b14252f6b61d5ecc23087e49f7e111f0d4db2f86dec75570bfe655f8651f0b51958680b67808fc3e712fce28100b58ca3f3a844b7c600a04aebe07d6a65293885291bf2ba8cad345b1f87b61088fba63c650fec82350186a630d44d5b896d8a6192fdf8e71abbe180834627629856d20ea0b57c9a8f81fc924be0b01189947e570d17ec2e94887e43f248beee1d9d4166a570a416569a66288440b20808613a8a5bc517b332ba3e7413518260462e3f042ff63d238640988e2027161f907c02062f900e8cac133f37)
(br 162
(k 8 20 0x170680b8caab5f63cf29944b20b8c926243f06b6ab436b08acec19208565900b68fc541f1d4bee36f3e85c0f943104ca59298ec325ff0be493556c46208fd5a12021530c12048a9b87715809d9d4298b80c1f32a3bb0c30ea96c9ec37b22c44509653c7b0919a094f4296c5406eaa502aa1510482e5f144f60205d941907c8ae686923ef3d9c3bf4e19b82f94e80cfc5129b1512255126d24e780d8a530fd44042c4c1111269c30487e3e157503401b689f22b0680858590c87e162b013b35)
(k 9 21 0x5feeb9b4ce535686a2b5a88c1b51298a87d1faf536112eb183f28575229b13e58dbc358fd8c4f948df842b452386660fe96d7e619b4aff2d8be406be318c6c7917b0fa069d0dedb823522c6b2256077632da7b083250ab4d22888d42ad1982c9f2c602d8cb2035f7b016ad48b09ecd53da89584424ad1dc16bf208a2e950b7a0434ce9bc662889fef64f93582a3773d7ea23356c2b1892653686099daa8575a9865b71c9d01a148fb298997e415080cd4ac492687fc8507fd3a410be40618cada57ca46d04b0cfa107054aa31dcb6f6c316efc7e4d8da132915c2b1841349f47f12a25eb3cfaa62954cd236f28183e90544ac5b854ab0c64dc5f00cfa3fa318e29350885f47e5ecd3123f9b204be959f01ff416a9940ffe2ff4dbd8de8c35bf2b214ee2ba53b011126d650986ca613eccf193683e57a2f42c122b0be6563144b66f488dfa12049dbd9aa9e0ca564f52afe2dd63f0ac2cdc50c8b3cb55f9959eda52023e204fd1204d76815a99e3b0ca05962404328256b122a006fd6a3f01507c8047e269f5dad674510c804762b47f97a07c9ec826f2c8130fc9757c233d84cc4560aba8822329186024f159bc396a2b46e3b6ba0ad4547e072a2e36a443303e49a268a812916d1895836230242f95f8ab3340c8808460300a442088c2423312b159505fa3dafe56b41b08c062a2e0565502651d97fc7e0049a8121a98daa21349f22b0a90cec171f81c28a24f298122999934362aae07fc364d0fc5214bacac04861f350d)))))
(br 148
(k 9 16 0x3e06ba1c4029b290047622d206a86315d0c5460f0bcc841818c61d3a4d4d85c4d01828066db3562ba291588c329761c44c39b01790b05c3e2784d0c41e59070eafd74d8d46d5e8299b4305646434d922bd292f80b481f29309d43f5e90eea2e07ec21601864a78e26cc217626c9ec5fb57a1cca9b291a417534d97b8a035f017909185b6d70862366b6e1d62f2ed19e02170fcba328f85c5fe0088c4c1e229b33c0311898fc836500ed482679056a135f1b426b11d9ece9508221f50abf4565116cd2f73209f2830babec51b10981456160200ff3a865853c0205289d2510b9d40a224a131e04764bd129f44300c4c15d6ac23328643602ae83c192241e1963309740403009ec1120dab8eb13341eb143bd9a53d3613e5c6051883d74251b79136c6163c8af6302b283fe490d9a4224a61b279f9c70d7e051107e170f88ab4097b258f07)
(br 146
(k 9 16 0xc16751b0dd6d521ca516c1fead672b9e8442905652db3d08b481a17063112d88c041a2d032b8581f00d84f617ab63e179910d12651685c3529691865b12a785e3c3513ac9e82207ee3cd26e40b2c43018f90643334785ba81a12a54caadbd14c0692151ac2a3d3082acb174e817431f8f07c0fc78cd0c4e1705ed447a185432cb325a82227cb20c664f65b0cd4b553692f58e990a85c1f0bb482cc4021203d5195f541a061600c4411168fc03e56c7e86148b6d4113d3523c2dd4622d91e17191a51f6a3489c4a0630d16d20b3100848ea8b668447a6e0a2880fbd03e4a2ae0bfec6490d8e8465781204dc2918b4c1403116c62d67012c36a231881219274a2c20529270148523048085742f8924d90b80aa20083f40116c084e2d49b529c2728c3f652462fd15d020500825946ab08d2651e8dc4ece1c70c1e050bfabd1e928888c7101a9c0a5a9949467272f48e640cbb8f4263c0d20c71652b81f2030fe40a492d0b07)
(k 8 17 0x2e2d1ec2ba189c52158bcd984248f0d8fc352b8ae0ff8dd340f901f2cf1fb28fa314d8c83a07c8d9686b319a8b6144b79e1ff3b807221db58c8083a8f1727402032d83a07c88c6c9c1c5199f2791594a6457508ba9b1ac3fe7b1af1c04310745fa5a8f070044a4306eca2521cc8f452a6c1d5c2902f952cd8a4f4ac0b81c03e56a020d03cd8b4f4f71f961e4041a0727c567a8fab0b4086fa4d6b0129456527a31350f0b48647a94f6ee251583c0d8044e0e52352e85293f4565237559e8287b07e59f2d30aeac2b4e85c115d3d814df045d4f93d1e478488f278944e17eca4f447a6d0c4a124dae9a81217089e5b2370dd74170889e3f2c0ccd9b2294d91eca231f8c50c4e9f6775))))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000010001000040008404000000000000000000000000001, 0x44441000055d5048000000000000000000000000000) :=
(br 200
(k 8 14 0x91152b88c7e1c59435d9d36cb0a2520ce527faba58461f85864de2497c7ca46f8d4a56e1823da329056641feab13482031a236333794803430db7e66540587a0ba337948ff3761c5060323007ded605a03b7ef3fcb482803e49bde030365273ad4f5bfae006367adf12ca828ae190b1121486812043c2319446b78512a5846650afbc388cc6cca69110500c860190c447cdc1fe5bdbe6fca8d2d71ba04de72a543f9019b24ff290bfc6f4a87d9d366f90acae37c4ff2905378bf44301adc7a8513f66f27f8b595111bc3ece696d0d)
(br 176
(k 8 23 0x19c55ca233758ac27e80c2613f423468abad46d9696882a2505442c2f32d9040320a34264ff1244ec68546cc685794a26f03054364a416d0d2c2156f8bf40d8a9189279b7f74216fade8838428301e4aa11b21a58de710c8234d432086ccc193081b15099bc664a1f8cc2a0f9208250586c55354ca41194e0f07258588d258b685619cd83e61051a0e3f27f9be4a66c11b8c427d16a68260e18f442a0874457610a9481b38231692c3f0b4cca534e42d9dc267349084826e90584b6d10715843128848203b7050cc26723e09864018854610ad86cf4530d8861b5aa6c4606412900d42de07f40fd6e93f8a10a0fb838e45a9bc0741291f0e7250980d1a5f86419a30707e8fa03b5094361313fc06a33d00d6c4aa7d1a0615410511)
(k 9 22 0x940b1d876c239850325914984ec723fc8f8dc1f2582692ee59eca378189fb01b0b387629ed0ca732386094da4c99d842c726f1bd06390e47a522b1fe47c5fe1859c3e83f4de799859c6512f6a58786e6fdb947294b08ff207a6c57f872da53570e4546571330d1479e375950a3b613783813f6e4a43b6e4a41f945838f46e3fcbac1409416a3050060f51828eca5360e57db040ff6d45a0d17f8067f98d0641ba19bc3c219c8f865a15fa14de0e37904ca39972660b55bac6e860317e195183b047f914c0c87d0ca60e3fcb1bac433711124ae0b148aa7c140a6ae71b915858826e1599c7a523ace47c032183837759a5b7de2b08aac1434044a66e0b1fe4140f9442286b510d6b160b07078b51cd6a0305072645fe531a2612d2ac235bac4c422ec7e09ff761a664b3544626414966fbb098bfdb616308c2d906a7c814fb4948151a3cc2c0d26836610da06268aa561f223dd0da938a5b02aa38dd92903f92d02c532bde1e07fb571b299bc051022d65294ac6dd838951283653068075a1e47d949e8130b34adcff227da473361488536051e6c15b94ca5371a6e2ff3d5a1c81f21f53194ae1a05a65bc631fe46e530511cd0349a9d358dc56134229914e1a353a160700d9515bffd32054e2ca53105daab0db505df)))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000010001000000008404000000000000000000000000001, 0x44441000455d5048000000000000000000000000000) :=
(br 144
(k 8 18 0x7659048de7c9e3a2b4d8842ba68845696112263a2b4d8845da6d5c562106c7534bb4b1342e210e94c320f9330361d0cf7eec0163f20cfa545c74ae07c898ae74074cb3ea56fa6eec1c488fc9f334aab8ac421a36aec4b378de1bbb26625340ec6e2ffac866ed946296c32daef01c1acf568fc0d1f5707c1a18e2eda4d44c083289538513006b696c33021fe94c0d41135dca83f13051811332c2af4826f5d91a18661f135ca07eb3d6a259e55c43364f071070f89a983e565a04c950981f21ae3331350ca126846139b5d96817fc545a9a1d4b104290d86496132d4f35)
(br 135
(br 154
(k 7 15 0x38c850213508060ce06656f5b1fa685f9b502d0417e87fb79bb00c4a018fc165b6f2084cd4573acae210b1a8945715aecec2b374b1bcd2c314b4d162115cb71295fcc2cb5109fe46e259a41a713d0a4463b698754d068e2ae410b0fce27a6a398e2ca232b33204131da9d5d766f1340671cdf27351b784cd407e4caae6fcd07)
(k 9 22 0x71f95c241d129948603290344abf378daca1441cd67e0ce6a0e3a039bb492c09039126b03b4a54960a378f442051a878031284857674b03e123d1fb480fc849bba80636814925720a1806be015bcaee21d014640700c0ec120a192d1f65e97c320454e1fc83b050c96370ef9812751b92c0b25cca3e47a258144333874de233f20805a5814867fb710189947f9bcce1d190ff26b208f8572adbca43a0b1e838da1b4062365948241f676f35d915c4905690bfd91fb8904711f9a542ae105b50635432f5063f34918325e80f95ef18383a3ecea6172290714c2dbc03b682c124103f5325ecda8be4103050de8fb1e92c6e3785ad94241b79043f532583f90f56c0f7aae2f4b6a17101c975a750c8e87e8377af45e92c9f66167019aca8996eb908c9e890987da4611988eec4b11846a16905fb767a02466190fc7c294b1940a332595c462fdbb1c441b50188c4c2cbf0e8fc46278ec0a17e42d2c1a030dca812cf4162604c272f64ff21c4ca03694a8461c6d446a60313372b1348f92983406650245306844ca5275c70780e36b09d44d5ae5b481f611020fda6995a4ade4211e84d76334a92c213e9c43ec73280c364b5d8e8212180c1c9603899a820d09c43f94300ccad210c2cea96ae2b07e25350d8d))
(br 143
(k 9 18 0x2b14a940fd4d8ccb25b0cc8c09a581d5ce336dd80b34b7d2d36bf37cac640bcd93eab26f2c5fda678c1584dccb6a12bb180f9158ca58262b698905c4d13fcda961342c6e0ba277c140e1e84b88da4ff8820a3a20db53ee525b8c6cbb269cc26c19a47e0b258ec7c593b84c75b933068260f9c4160fb9073e81f890597cd2025838e1f82572070897e4993a8240e11632840e191f948981483dd9e49619c0e47cb089a7b78320f25852538a5a4f34a269cc1953848127a5b8f4dc16261dd1fe6b20a9576038d050543203ec9a07389647e0d2941a3f148647c4c411ba947a074f5d8190fc0cf869133cc6df9ba7504c7c1a4d84cc307dc98422051363e0d26ccc0aea8d119e42c35cfc9fb02e189914a6c3f723f0681534067a07e819b4b068151a619340a268141fa731337854309b890f9c52c2233038341b0bf512d94680fb1c6d4fa1923ecea961c43332810ae2a47d9d52c1a260a0df27901cd8f27d2584d3cd2de09854360d834debb20b8df836a584c64014543e5fb279e6243b5704c96258581d3603711b5bc6f0d8525)
(br 147
(k 8 19 0x34dad45ac6a7c0b0fc2a18543fcb7db21f8543a3305444ea4b069281f8d6c8288fc3e2f90cc6c0a1829be0683904ed37c876f325283486221036a3f1b9d54a4a43044c21d258542c5e9290e14a6540b1b95807134280cbf2504a96bf213157a810843f349e4264a0fdb50d3443054da7e1f5e98b020d10da8212507c904140ff5c446030680e8604c9ea50576a58ff32a0fa234b34928ee384ab503e41a1d0a8d9251492d2a9f00b37c9d50c4c9e0a12908ac3c4da69329b2521876ec7903a2cea3fcb8d2a049c4868bbb4d92c56de1098a433a81f3588c2975430a5330b02260dd06b154b8ed7433cc086e9d6144e54422fd10dbc6f0992c42159b2d5329b2bcb)
(br 154
(k 6 13 0x2ec16750ff2367d06a1a6f0fa0ccb15ccc1a1f15e2446379fa68de0d4107e63831a9a43606861f8cc4190a24d230c17f85ad4d38e0f7d4b250357a1fecb74891a5bc7e861507)
(k 9 22 0x330680a071460fd1fb78340c56869194c56819340494e55977a1517a0b8ac10e23f054288f6407fdbf2a1fe97a1511a481feca97fc95ab01d1223629dcdc36d44f8380529a5509aca5249d48c5683407815742835a5658281857079bee42b84d69d4321f8cc921a4675a11ef1c433c62bb58126699dc8dc1c3f1fec3697f6ae815f1b8d43429534928303f18753f24b197c2c944254a11fece07048581a53723e16c1c125f1b8151bdf8662c4481d4b6e04b680963bac2a5f03cae98c6a6161a82d87d7e19d9ab0934a95327a449dc321f75012c66b1eae434db83863d9eb0541a0558db4a61652054192d8fb1853d65f14e2a1f0c9e8dc44144c03b68fc1f760388c428871d960633b7905e50c2b82d343a078530b12874dec21fe4bfa2604dae5fd34875164f6f8bf43d5d89a6daac9486054d2a703ec16955a9290c5fb4a3a82c3507e5b39934cc2a75436f895843a5597f44ca406ab50b1bcac48ff26b3047f999119be3710c0aaf42e24466a536e2544ce675054098782c46a52b9d5350cfa1d67134fff099d4862688df407c87543133e835133d6f9ce15099284a9eae11908261a9d415e70784c941404f4c46754d03e4face108ecfa58163b1a87e367d2b00fb69d4d7648ff35805945b4ea0903068e2a60b203a08547eafbac10da07db4eb06155a83fd0a86a3fc1b507bb6e820a208bfe0c905b4cf95c508ff0f93fca675a10d4063705c2801841a10f838cc2422ae8506fb4e8cc1ce6c11dd725f538482812db60ba80a6ed68626078d4435e89835a189948752c1dbb8d))))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000010000100000008404000000000000000000000000001, 0x54054001055d5048000000000000000000000000000) :=
(br 174
(k 9 19 0x43007075e13ed6a00c2ede57833e80605038ed34bc3b3eb4b7c9175b05b2077124d019395857950e8bf210e9ec620e03a78510182c9cad7410b1407162b1d876944e9b43b050145e5423069584e36a54fa06ae1629a17953681ae627c908422b1d8bfb4a9b73d8ad7df2f41012c1691c904691c81204b071c1e4fb20d780a8842d16372383a743e3e9344d399087c9f6078053a1f03485040f3b9e28200adc9f61f052f3b43a07e8cf2ffce2f68b23adc0fd03c1663389097b1e354a0ec24163482c723e8e49f641010e4bc4e814ddc4ac647d11c1272136fc6e5b2380305fc52217ec16aeda06855341476b7c82da6bb9c8eb25f9d0f978fa238c60326ab414d773ce87cbc810e9160e4f395d22c761da189e947119e0d6d268bfe428117c8f905abc693a4d0f8cabf0f964fa392b882592fa35bf3a4d11978fcac6c2ffa2459788439e671d94a32d2239a4320d3889103fda2515f85b7b0f0cf68c13d81972bf5100c642c14e7006e2bf119440320b7c031b5f8fca2b6b10b9d0067316c1fe760af939dcafc0ff3bc11f18ca2268fe477165e03f432369341d3a2a3d91c5eeb1d93b82091b47e1d2e8866701866742c40a18618b07c7390771f0c9053ac62300dc472562e8bcce4302b0b1b815ccda0684a881a07eaf4fa066bef8048fec5e42df0be3416a51f406a52b190149)
(br 150
(k 9 18 0x27afc3a45874430089ce51c530a90c8b10cbfa1ddb55a5115eacc89a734590a15911598828a56d6aa14567a22ce40abd1e9b81c93836041fd419947a01750bd17fdc64ea6010bfe831ee7850a9c083e713b8dc03163d8f5160b5e0754c031a150919ead2bf4248109c3abd17a98ae62068fc3a31378b6717a86011394c8d012077301b049f6679342f1cb6a35acc1c73069484398f53a171b8498c5e712b0125b04d8c9cca1c89f60209c68e8c8ba1e87a32007bc0087c9f64ac0125c69d9b20c91c24ba6775038273d2e8bc096789bdcea0a6a5e93d4a8d224ba8d52ac8c4261854aee811894426b646a94a232338f462188283d33db8c4dcbc2590c46763720c5e258dcac260a3a97502a507696192b099c80c9d9581c26353ab3808358d0982b1c8d51675773d8561328918262b1e828743aefce8084a48063302856051d834bc260bc5d426e610763743a51ec0697a49ac6aa33084d4bda299dda22b10c649603ec3a21ad9b9ae3d15bd8032d8260fdbdb650c2b07ec6497ab3206fd7b05258dc2f0992c77da62750f)
(br 90
(k 8 15 0xa074591cb23700ec2c118ccfb68a54a16d268dea807f6c1610f2385856d714c560d13879ea2c6ece08cfa6521a242c3ae750a2b610f1aec60b96d62c56d144214e9bc3ec6ad73092c56d6ba0c0c0b2b413dc820f37312fc2fd978f68b0399c45a0ca88503bb06d2cbb25a74f66a164f0bc664f09c5eaf2b0e866d545bda38330382f1c622f2585621a4a54bb41eb37390c41b2180ce41531ce436314b750cc0a62b2d05be4b8d)
(br 178
(k 6 13 0x1ae3b0346619dc9e9ec147175ae4f6c11d9b91c104dadf3b02f683a2c212042119631b5bee204fb4faae625e09)
(br 108
(k 7 14 0x2764de6a0f03d2c06ca80690cdded0a570ae0956bdf3a985b0b855ec3a322b4162d89e179d1c5b0c874ae0bf41a15c46a75ef69e3980b9d29938548227ab84e6a1d630ae433188e9ea62057af109f154dbe830a8ad151c8c8484293855ec17f55af60a01413ce8e624b9913)
(br 138
(br 164
(k 7 13 0x173ea0c3ea0dcc839d0f0e4830b13ec150d1909a4207e9bc3785e0c42df4106f830b9bec4fb5a87eb82e391086f47c95a440a0b8788e0b99a740a3201bed783207e419734323fcfa650ce16378c964560623c18330b1b8ec0ff42c82ad219bc320bae07256610f819f4ca669cd0c6f1d81464433280d6a1f5e922485ce6378de743e0f064a60a6713)
(k 9 20 0x155e9d3de0f6a2cd607098073b5c878564ab5c9a761f7b405d714c1b5e1e15899e8d54a8560ffed1b52a4d6b9eb082b07f4f516053717e0fd92c3195f2664b35d34061255c573bd64287307f53b7e8515b18493ef5ab8ae7d26897aab6c201854da0ca26740ef616215d2bf9539b5d164a80fac572fc16360392d24012bb92dc490db18661f577b269d821408ac96da0cce92a0d13269b9c90a37d8060dcaab8ac07132240e77b5c2beb45a9934e410a983fa852b9f4577213674de075b800f582f543dec0ffeb907fbda2c5fb0364307f8264d39b2db8289a3ddb9bcc89613e59e531c898ac070832a722d94449853d816dc0c4117c0c13134827205285da13991520c83991c8720b37a0adb685fca857e593dab456720535073a2d4c9b7e85159c816751c058ed7fa37014fa1c985ec541b56a0434be0297e7499035dacf4185c644ebc4e504411b6d1a81978858321b13ec1fe08233d14297f169d610cc813eb09d8dce46b76132160f1e84c6b2acb3b4260986c6b323903656133d07fec96a6d1f4ec1e991b93a0a864ec6e735e2ff0619d0f05778e7abdae1e2b305aa77e8c8e516068982607f8e6e407fb0472d57b0b09dcf0b0349a261be5e2913547007f764d59e37e89baa168b3d164dc3d33c166f158c9d826bb1a83c393290c9a0d330de1637710dc866506c492c2684d5b31999c42c1b21e0ff0b35d74967))
(k 8 16 0x1f623012b1021dd560bac008762dd606a14ce2a2bbaf64631a854139647e158b5718c74152be49b0ac216184194f318c3732a03e011cd7fced551b900466c71636874150110cef3a16f6138049d612685fd35356140d1d0e2d5d92b1b43a1479c518b9d0255a6719c321d153306b2a6d5c80bda3802072187b5fa892aa6c50c8acc45fb051368541a090ccabd81a3a85cd12a1d7b17edb2ce6e260255e4b61358d6ec04c6e175e00d84055855c9e1d1b8992e2c3980c6a4b61159d83fe9862cc63192cecf7b747a5)))))))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000011000000000008404000000000000000000000000001, 0x44051005055d5048000000000000000000000000000) :=
(br 148
(br 146
(k 8 15 0x144bc1f2486c2d1c1bb9e1602055f061ad470586cb25f5b17c1f6569dca61f05b010b02af86c44264231ec20b406e51f1f8bc0e1605ac62b87638bc220a67712055e248081c5923844e930a3c29e3924da021992d38142c24244b6e90719a851c560fcda49014781c2c9e46318244aa7238021f1103cd81fd9699844f0283f64a010948c69984b44b6a17c043e268058bb2d39b75)
(k 9 22 0x178281c021d07e6d8f3c8758c8f07d818cefa11d46d3059793c8c6b819b44401f286c4a265b4371e690760d6d2697ec84d0e80d1da660ae8ba22759b01fa03442da01413bdc677b8c8f4138b683406978daf21d21250966c14d8ab50044f929a0cf2c521030849425044ea064616a684afb9e00823308ccb6da7d2c834bd045f104fa232f8031fcaaddc5ff10834bc9f60c81a4a759b0f0a6592f8185a7db50e8e40e446716d0697964be820197c820d0eafec0660ae23909406462086934bc9f6074cc3f36570e014bc06de402672f388ce3e96c4771872eb087ecea21d74455e00a9c24233089a2d0ebe843ec80888781da3818744a6111c477933b881f61e42c8c2d092b07c0e010040e0087d1ceac60bc06c2e223088021273761dc0af2834a8a70914e1b0902bcec8216d33812eaaf690d20b5d806bbaf2d2b0041d5eba8e425158e6d61c731280119248e44a004b4d3ca9a4181c0c193945a690e99cbe023f750e50f011f80e4a75b59bc717c361133c7e0702ae80e5d0280a5d632f0472f08a9edc8c168fdc71e41129a4842301b04690112cd83749ea1a7288483c048081c446d698f0220a5e038bc0a695d4df68bab71840a121787813360491959d472ad4216d69c7cb))
(br 150
(k 9 20 0x184008b48464360db586f89f56144c27002008c81ad40f90d90802231f84c362781c716c5a710a86cbd0d88e4e263a138271304c440f94de58563caf08c9a1d9b6f86d65d290807e81835aa0dd81ef4c8b834ac23bf00484bc23c544647064cd222e0eb7dae190111d22064a00c4623fb807336e2b2d0062f0a8383a0d6f94a42020e8544a2ef216c850a61569be192eb6a749a3091cc123eea746607cd098b60348e3c0101908363a5a221e085021d011682a5b4d8f4bc0180c7815a3c2e1f36673cd880707874044e2d03c1d01138b4f5161684e2d2683ec81f5f8e7600c647ebf04b9e30a486e3c00cd8b4c24d86e3ec41906dbf1e00fd6ad094c464e1b1d0a8044c1b544f46e1b44647e8fcf48f9626876c403238fc1686ccc3e4f2389ac69cac004763c5676098461507f3c13af1f88e8b0c8b958070f85c0c84038e126c8121f8f0994c10d1b9c133d03ceeaf27a3c3404234781c364f09826215ea99681d018a2260df2262b29c693c248f024f77c9c488cc4c1442aa68306db81353069e87b7cbc238f4b61eba0a066a5612ea381c130f85ff0cc261fd1d07c037e01938138f6b826369e4023f511d3731d36a50704dae9b638dc241b2104c13b109d1c27092b8b08c3aaf3b3904232495888c075471a22d958968578488d1e832700c025a260988407d84426323b04c9c012d3cb580f031680135c6b9c9ef24784e585f04d7e4f022d01e021721032490dcd84c740b8e0370fcc78143a26792575)
(br 154
(k 7 14 0x3d9a3f03c1601c2da82e73039da0bdf0183e4018380611814d01f224a69c89a034189400dd40e1f8344846032712c089811139648e25091b83c2a038544a1605c2bb2d34fba8c6490d81c327312436132d00eba4701391d29c760bc2a1e0b6f8ecf439528f8092505e2a46098bcb41be44672251d332b)
(br 146
(k 9 20 0x17150642d03390387e931e4d418b2152fa08478f06d41ea846140c0bd7e2d6d26a381c124be021f278492f8089efc0f1f167242a0c221e01c731e2529c1f0a42a3c1e2233235301d1a0f0030b9c40ec2178885808b69244e161f1fbe05bbc9e1be57a7103a3e64ce0a8cc3307251c84929ab43239071996811071c8f8e815b7278cc2f19924b25f13c9ce5be562ddccbe0e905441d1697c0c0e11eddaa07088940fb11dc54c23454be1611054f77c14830f905022f944b20b9651a16231d20456ad07c0e4a270da3a2b3907e3c40a0c8ed5478f85c2c02a604f0e9f128ea3c5b01df1443a03128025fdf0543e512714c4e150a60ff49ede342c14244f818e42a0fe57a057a4155112a78120b1f0383e931e00f92d091f8bc491687d1e0625810cc2fd64667a8f02c6f4e12df0b4e4ac0f17c030eb1d1fab32178884e5119894270b09051b09c4611168043f018150c80ce46c43918257ea61e8df7c01368fce6cd6f8f66407e404463c0123cbd392700c6f9180c2c4787c9e723f27538511e5fd6f8adc509088c67309c82121116818098708925a600af45a270b85483b2097a47a1113c7da8280b0640c464e5f88c278287c9c241b390880556eca05a6612d1d75)
(k 9 20 0x29a9ca25d14c2c07e8b7348e2549c0fdb34c2177647e5822471b6c59acb1700c463cddb356207c9346c1c5040c021a1f9ddb6789e32a3f159dd06a64796c1ffa6f962b18b446a31ea392ba25f2110a27da7c42a62d0544e7f9a23c570e993ce582703118b92a8d19a0a21035d8be0f90f28d054d1b006917910a3ca61a1e08c2c224102c147608c2d6237be3680c3a134424f1d138d808c2c04340361442161b274910a810d0d8064eb200f0a278eb097427c2d84075d2380811010a86d010acf80215c775074010041ff0d8dc75be2704cf9d8c837d9e3a2a8100fd076071c1a0232314746c4f4e81c0ae7ab4be398680a0853068080c7e2715a81010a8c86c8443a388ea51bfc4e2e3b0f95bc80b86a08171915cf807e8c905ac7e08c3a2b2ea781c3f0fdbea2db225ad3e029227a1c2e751be1d40a483a1a15010044e4610b68096791c278b510be4fc270c8741f3631e0da03210b808fc5b2085c7e662497c663f38854571603a1d1e764397ec22b10f9a777200ec26897c662b3888e2c2d746e110660fe87d5fa1fd80b0326a1d1e7600d8c2a118b0be064d588ecad1cbc0d0181b1e178fd1e365d9da0681c2e3c17a3c36048f1b490851e0b035f4644f43a3c16cf23d3ac7018d8368f491d0ec66c72b2d39)))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000010010000040008404000000000000000000000000001, 0x54411000055d5048000000000000000000000000000) :=
(br 176
(k 6 11 0x1884eb51fa98220215314033603854153884ccc1301c54140a83a6c8c6c0a8582fd5a96c1c7e2342a0a36fa04c32021b0ff646d24b)
(br 142
(k 7 16 0x7e26ce69f2d84372159670e1c428aca5736276308cab5211947e1faba5443860b8e43995017651cc297ef34334922b651f8e61d6ad7310b02f9b52d9652a4d85b9cf40b00ae839c355856b5313721c14032cb02839bcb)
(br 90
(k 7 13 0xcb188e41fd8c582d62b75949420b81c649b03bac04eb0391858561254c1a1b4d864ca161fc31ec6521c842c35566226617cdf964d52b3d0c5d69d198f472072d4cb6603524076509c7282426e188340c85b29664d328d87a566905)
(br 88
(k 7 15 0x360b0b84c38afcfaca5b098c8463f35c94278a5a84c7ea617f4ac791c8112d8fc4c179b2a4d9ed3e131ee54567a4d83472312ddd6632156a7bb3814a8b3815b3b0ad82131eacc14c330c0ff0b1581a760503536170947c0a626904fb4a8c9dce525b321)
(br 92
(k 7 15 0x65944e010a8e6ad158cc328f42d5a07198ca7ee220804da3f159948c1afdd3e1363738ec133d31464445c251596e0598acd95f45fd8640e3d1d94c0b1ee88cc0642d663bf11eb28ed1eb881d3e151d888d8131941dc4ae3b0a844511e8ec6c34b558b2c563169)
(k 9 18 0xc6852d9441fe8367651208f89f3b0d0554c09c4b9e3b070c6ca660da9cc865098d9243e9c466111956617395696ca43db2858c8391312b5d6612b5d660e0dc51b56a3f5326c2e05c2c953e3f06cb635a7cb60e194645c3285ce56a9b2c99d987d9f34b5ec4ee0429a6a74834e8492fa45727217328a6260219004342c328666cf2311c9360d348e404c3398b9d80097fa890b85ea86fd05864409947f62f94e949995842df95c440ba344e15133e8a6394900e2603accdfed7412c4fa392d96682321344a263f0d290208be53ef60208272112f85404cf4d1308c2248928023241170e4263689715ae192b86858ae33104b6233901a25408b82a66163630d62291c8587f6561c8dfe17e597b3908a081761b52d8410c964e70c17b1158c20b15c39dca81a9b0ac9a0cb14a2163bb10ee193912d99a46127ecc496b94c2b2885446c5b10ba326c2ad72b834ca1d877660342c761528d8962b35b1907362253889b25b54908d360cb5c720c8ed867cc308d58ca270a9b465176b0022fd3285d37da820e0ed66823f032729bb1064824934b582fda438fcac7c3f1296c220ec94cd1915834a4c49b0b87c0d2881a71368df6038ecf76eca32ad8c802311f8943e83299a41a924a93f663127c92573dcd8721a1c67c162e82188176123f42c2917c85711eab9a8caccc840d8f834a64d82e463b04d1b6a7695c220b7d810441a15004fa71171d82e1f1d8dca805e066c2c26f62366c664dc388d1dac66c2c265600fe809de081cb10b35c0d415a8b8fa2f9dacc32ca4d85c165669213d))))))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000010010000000008404000000000000000000000000001, 0x54411000455d5048000000000000000000000000000) :=
(br 142
(k 9 19 0xae5b0843ac19b02adcc70f85233004fcb60fbd628be3729ba4525b07be93ec5fd8ca1926e261ddcbd4180c013693ec47f8949a2a6a05d1fe14938141e13452061d359503c032930c1ec2c720e1d361d03f07bfe4a70aae0a9c58e0a19536ae8102876244c3703fc035a8af3613ee7cc206a4ff9b4f98404a41584912a47066d3e52c316aa52b295c64a7a158142940d883c626e0aca47ac276d221cd59f2b1389510842e7b52680a48b621158046e320a88cc42f8ccadd21901f6375911292a23a5e94a3a7e721280c00d897a570f29658c412456c3011f8c4a4e6ac028192a3a3bb298657158c457159485615370855a3a72ba188e4021c83e1c4d878320f1ffd6e04ca018e57a32a488913019383c270ff55a4a12b4ab8026912b94010a894169207f42aa1568c90802253a45d295ecfb5c004a67d0e314902ce474d72e9a407a4546134f2ecf82ba84e59b3)
(br 150
(k 9 20 0xcf29b24ca00cf61504809a806cf6397e7558b2494ca5305014590c84c08261b298ec01ac41e4a391d94d5c1b4064d0780e39080a3f01c080f02ae7252c83cec265e8186404d67ccb1b95a7758994dd1705e7c265231002655f9499800a8ab4ee520a264ee291a7ae79cb648ba25620194c8c010342ebf328671c4c0b94c464a1a80cf848230a8085c06638d75d9207c0acaf202878bf0483c067cec134e85f85f27b3c8bf442523b01392b0dc190db281403c322b29758f4ea6a3d85c563921028520c80cd475018e4840f0702cf80ae80e4763fb17ea6413370476e7a560796c0303cf8e5924212502bd1a994ae52088d44d018d67cec264b4a205222e0f0ed4a08456a21111824f4721c97a39851581fd792901e293ca24acdcba1bb0a3259750ca373c8e45fa2d8a4a26a3c8d4ea42f6021d80c07a6ac45c542503fa2155a0c56128aca43515bd8087c159d83cea2e3f019012b1a83d44cc350ff9193c8083cd8170f83e29574d84861014095cec6e1a9740c8b89e6a59852bba852b089806190646cd4230d6234f89c295e041c2b8e47c2e07136b6bf5a93c2602f62967cab1a8a532319cd7eea071302a2636068ed4aee0a648810318b2464849ca14d83513fc04a42b26cd43c13fc04ec078647602ea00838294fb5c76122e0da7a751700c1501a3ec4ff2f856f21aba808063b65051ae2e9b1d83c1775810f4bf2b948146d47e2619290775962c93b04c06577507fa09838ec037505278d)
(br 108
(k 8 18 0x4a1a350da64012089c143a26f3c2a4a8c536814cd695c01019949fb56c28163d27a8c22293b83cc50a8644a650084a06f60a4a9341a47062feca6cf1066a4d0684e629b0acfa496ac94d9952a0583e530c80dec220a128558a3a2e04fb190a80c424f0113a040c8095a031d8547ec20fca549e6b2b8824f0e0f83e17024cf0bbda14dff2a570062e2a6503287c31b84f091bfc2ef6022633ec9e05802220927f38ec738339e3b278e95e1de46189f7427e18c40cc606a7c9510808062127795d0842e1f00fb10a14042a32339b39)
(br 90
(k 7 15 0x27e7878dc4f21038148d042ed611b8f9640e4e0ca6c073102a34b21cc7b7e7b1981c79052c80cf807fc433ebd1d0186e81c64073ebd17fc1995064840459c0802376a81d662fd1061c9c875113a2b10bad86c1010c49dc36a8582fd27ca5660e09c5c0eb300a1d9a2b377901c9a06474b22b057baa202279b39)
(k 9 19 0x6f941e78ff427ff15061a1f07d06a60ac483161070c50e9b118552448818ae91c52494c94419a85c2a9b14c0a0d6289c6a06026508431489d93cae27018ae0300c9d6636062095980c74ae17cb0ac9020d0540fb06acd03ba5980481dde7190763a002230b1d4a93c4e6b4119a6b1885566194da020d0f81ca2b31d6119870ec821093d2863989252ac201088afd6a96c2a010e802510b60366c330c5615337b054442414f3d84eb069265404bc54422730185627ca80c349a2a4480cc73d8bf404a415008ac412f85cf10105c0211162bf398b8ae2b180e2ff6553e05e55b69ff14081841072c97d122f8cc4611048ac5202a64e87c02148561456248e87fb58c0a8858630ca8cb6f66292475026e25614ae6280c1a2a6518a2e027e260758a3daac6e292b2c84c044e0e964017327d86cd3b268a89a2d485121d01076cc4ea203859852890a5105e7ab4045b9447dab01599089d022b199b3933c324f2c9eeab01939da0215eac62098d085dac3008dc0f3632c38425708824c5019733b8f9c4aec33e0458ec34a0c878bd1db0b049c6083c44be7892484040fda9403365211fe09074e86403c294d849e038842ec7270f8822140d986559a0aed9e33c640605acc0fce4f1d05ff2a0200c1c071d13e54193b02ffc1957d99fe16afd611b81c9e3593e54056619f9a20b5b093c382e1f0091d010b8446476398259e190821d23fc044f8e165d9cc12b3079b18216b300c624e5989c008bf5248694027545c3d8be6d32948bfcd6d70581feab1b90e7b02fd63095c82ff0e88432538e023b2b3979)))))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000010004000000008404000000000000000000000000001, 0x54111000055d5048000000000000000000000000000) :=
(br 140
(k 7 15 0x8b0c32e88a189c62d628a9fb41e01752c0df874ae0044c1c76051103ca4f43d17aae5788c74570ead89e0a2612074844e0090ca626ce27a941e0169c1eba279a4242e81cd20fed6779)
(br 112
(k 8 18 0x691d0c4e2189c2e3c219f42e16ab10c765d8f6f0665b19084260f1b25b97cd38425b290debf39ae91609dd6c96c0b85f273bf37998c81f77098de32035108f19131a80d4e0f144a4f41310b38bf02854921947885b31aa6079da184776fb9445104c594e288c812151b3d00673288cae8bf028754e265d290b80329af44c32924e28a140305214b65f93d44a55d00e44676e824f4648d024097319043eebd77490169)
(br 150
(k 7 13 0xac330b81a1747e68dfe1e8e6700ffed1a81a969594adc1719c566662121bd168e458494c14094599c1f3789c0a01350046252761a866130cd4286150b994f3529294b54f421804447604dcb1353a784424a7699a637fa9d3c08c06261fd0b8894e069a824a41f93d0f51e4f29d7414827cd6d1c1e6775)
(k 9 22 0x98553d4a2d8551c308b4ae96170885814ba508c28e23128578344c32e50e567cd7698c084ff3694f642303c468bb7511c4022e02d1b2f83fb44b2a873976c0796b3888591611217db4a988584415bc17058143a53c3e7fb1bfc0304c047e2b990cf72c0a7456021f288a22fc87c8e27eb4c0a6ff0b6f0915607cce16ab6f07b081412763382c329195c4f5bb5492b6967b1e014090185c461101128ee3c5ca7878d43116c53610184435ca8755f612250bff408246c04a9b5ac4d403454069d00e288143018c4672c0ee5be28f5e9948601919078c0102823530185fb1e156b08605095fab09429b145f202008746443008a400b142a198f113d0f13565c782e5231cd5e98aa11faf4b6644c13184c401f62900c2a741fd6123ee49f5647827ea9d872c2c4ab09e8c24083e3d9d2c3cd8a15ab291882c2d0495d8abd085cb048baf665848f04c2c7a971a10c4412016280243531940243028c811d842476250b07b792c0751e08c1ff3d57d8481727da3cbfbcb13079ac43359904b2b9ff44b12cde92bd61279485b7981a1f61131100c5a2ba981426af641903ec222d008d49129017eb656c2d2d7409a049f66f3580f07fc659c01350320c8249f25a238247a5ff04c3f2d31bd7412c8e2394824ffa12cf43f21169899af66ae6dd40cf1e233a96878a4860da86162d0c25a437699ca4ea3e19cb42d1f9d03248864942c5c0b51fe356a7032ed430e85828cee513ec58b6c3216ab4906422ea021253652d35ba64327511e7500f944fb193543a8949010979))))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000010000000000008405000000000000000000000000001, 0x54151400055d5048000000000000000000000000000) :=
(br 154
(k 9 17 0x74b2191680fb2c86412297b0321d21cee3c5b2c905345a13b6c0f9210fe89a35478fc5f1f90a141b1f964744e3e23c9b122d15c845dc39cc9b061687d0662478328f3d7587c42570309a195b2388ce674ac807a38ecbab6290669c3d10ba4e616022d1d4b33dba44808c49a10c4762b74060e046a1f1c83527eebd224499e5695ab7030641017b07c7e151c8e8162957130ed0a2b504b2191687f4271f0986876631685a322fc085901118ffa4521d004ae2d3190a355e8b4643a2600994bd57168572d21004752ccc19018c54e1b079b639258e801098e90c438981004845c0b048e439351f826657280fb13fc2665490ca183ee5488260f5f396e4190790435208f908081e0747e01eb0fec527215603ce148523fb2ea6a381612660820f870118c781901164cc3e3f176f)
(br 142
(k 9 20 0x9d07f56f0585ce10d8d125cab9f46117184b6b92be792a576b8f1842613ae44a5b2bc798a7c0caf40436168e88c1d0583aad109bc6b058545faba01ac462230ec7802034f00c428f589f4b11d9f493911e250038f37b089c18263a0f08f138323c74c405a8474e41d0d9bcbad900d9e65128bfe1d118490da3fdca7889874de5f318f03ac33e8e09ae40a09989753e5e8523a313903ac28eda0c4ae1b0b27a34d60f21d1a8e135e96ed85347ac40462230867d278e4bade008735a258f1bd1e0121af463b7a986fcf83030040629b9284851eac059893c1f907872290a44e1423f6d5639311493c84db468e49e2902d74263a05370c1bd23f516c20519e6b0bb0ae63ccfd709d279bc4c4b1ed747156d75b1981409b086c0ba189e3c2c03fa0f05d1ae5171e6e06c2d743150c2a276b8184e343302975bcc72c04c4247830315a91130cde8edb6053d1f4ba230080c621d14232421b485731e16cae20c0c421e158f168e413c1a3c1e3a2caac728707506990f07c7a16fb9e00c3ac201ec93ec0767466ba4f13cba0118d58231d18eb84e0e8420216158f49084212ba6846652bbea3cf10321d8e73a1c1929271d9f67)
(br 178
(k 7 15 0x12a0a571058ab50a864341530de8297b208297b530a8352fe9f8b40c330881424271ecc500a4a18019cd0e0d7a274a8540121854d457e8149e470937fcf82917008073e2fd5add13fc3f247ebd80d50c2a52f60740cae2d4d00c012b8b42243355318422165fd992b4170b4f8b4c40c4a64ef1bd0067e1d6da4829a545b7e1d0bfc2478de9a81e61cb99cd)
(br 146
(br 148
(k 6 13 0x5783fa13bc1af4bd2f808010cb157bb27b330140237f9c6630fb04be0107c94c105090dfe8f1e18d42062315ac662292fd58a10300ca60a010683e0d062c60a014735)
(br 163
(k 8 22 0xb26ff39558dc9a138482327008e51c97dda85904a3c496a2b9380d7c370289c03062180d2a1e1d002034318802272313fe05c3e07c9c8c4872a0190202bfb21d062f90db6643b8e10c12270edf80977198dc0a8e353fd8be1d1adb50600d7a4ec52490c9f6119b25fd00609010f97ecff607c83f45ea3c9c864790e24da0f49d7c3b6a1495c62110f5fe8ab0484654395e804a401170ea08ae5f41f180618d7e72030911807fc5ce48f2384808050fb18dd0c3bb65d2890911a0cd4ae0685d1207ce49286620d4723701110b02c023710cc4ad0dd0c4443138026a471b949f80a19804462747e272941ccde86d022081f6335708c74b49107b77471f8182711c78b6d411de80a92893125)
(k 9 20 0x731a8243f1e270ee5b028243f1e361d1425b0b8150d7a3ba857e231f9384e911f928cf14138286d7a1d2d0542863c0a01c51687c9a862d964ae318293c9c32b14545b208851b8129f1e050be28b49a8622014ae4e20a1949e81f8f0149c4a8313c62330f8d8a10a9cd0c4a27170e8270da0af43a5a0131e9e330b812873d168c714dfe054090ba18b1150fc921b03e50c4f8b1e2d268330fa7c6c92c55e8a14c814da495e8d9698e681b4101119988546a412b8146c5e82e2b187b419047c021dc9c7799052d0b58a3bce0ef0631c51e80a730480aa78fc631e5703dd63705c516a0934008ee9f0a9cc15042e188e63c5b0fa6938be400f94fdc1a189c0fe0c464143128044e1fd09e371e8060c5a5f072251f1b13bd877831889e14091c9b55c1f1d2143a1e882277702c07ec1cca3d0cc5209242a270e8b46c140c9f01e1512bdc1817430246d5a0da744eb604828775085d0c4a22214222e05318f004862d0a80b84a189e3c2701f609c256c668627fd1e373105410810d81b054f9485e0d0c82390a8044e062249c5b7a23c064e651c8b4740f6336e89eac368706bd1063603218b4c42a088ba68c922590cc6e052910c6e2213873271f94a3c330b8142427152b8be4139242e390aa787c0a0103015dd1e9b8cc0a1100a2a03199486611313295a0301190d)))
(k 9 17 0x1a8680cc60e666030f8698c010ecae1a17610b218860d199229e3600466160d8198d749f1382d448753a035b488cd5a024390c5c03328044e1a3205c1a021d0a80c5c8085ced64030c874ca432984f989350c3a271f2f43a2d0b524b24f86e3a0319010a64d20884211d015d0a64d20874410eceae81b614f17790020fd8c4ec1d8c50d62151f4c60327410ecc6b118a493a1f02d5b623621804b6218044f3e01b58da6b06e125b0113d8886623204f120203368553a1b0f802530ca18bfe1d358f1e27d0b90ce40b990242bd79642dd9390bd2484ece383d3c991c9021c949688e24af4d54e0f015d1ca128bfc2db6ab1c8ca9d1689f201108c8022d164e41eab57e80fd8971c0a0d9ec00bb95cf7ce036ef4e2961091ca780fc9cc060c844042d75e4030647603394244611010039ee5209282e1918c323b019cd0cc45b1184419250f8f6f)))))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000010040000000008414000000000000000000000000001, 0x54151000055d5049000000000000000000000000000) :=
(br 148
(k 7 13 0x692089412b29b4d332ab072ca85798bc8362089a4cac3128149e209944a57088c58447698940a0fcb0dec3c00c6cc432652482d1fad52a62862f2c4623f32a089b18d888718b888c3111d7250ca49b117e85812992fc5f921894448eb903f2b927825441123824bfa049bfc0e21f61cf02888b60547014bfa37f9785eed0b13)
(br 154
(k 6 11 0x6326a9f188862d3b8646c1e264ca1e20d06c43d088dcf6c302c3f2c558183d1a15089a979868b049c8c357398442d088347bd10b25)
(br 150
(k 8 14 0x610b89d320910d5c088246e862706dba1d13b08e6844fb646e8627670ae3716c2faaa7a1079e8398b2d8271fe96d1c0a0f5106435d38986c0189874360f2d0749c09ca3336e0a20c4e51b707ec120f3f0a9863b113503fd611b8c24e10c263bcf35cb4a2360f0394ffb585ada32621b25aca678c46a418644c460c84c7a31494312486130d0b42d311b09219188986c466b27cb)
(k 9 18 0x834aa096a5b125942c55ca9946a322082c32d53ca569c0b09225879527368834923995566d2103c4a1933cd6da8304a116d0c9aa9818220f20802e2d05841e0782c0f05b28d6643b91cdf65b0288e581762360a9b5ca2fec920782de4cf9620adc861933b28ae031b04216221a06406c26d11a1cca0d088b97e0508306196507f20ffa2cd561558a25b3d110f40a09370bc85ab028dc2d08361bd63218dc454c2f0244aca00d848e019e8fc6d1702888d8ce4e314da5b57299a66d09d04115b514904e27fba69c8e85025447baaf0c44c42891c064e1b088a52b939e806b907fc861b13978681ba14287cae7105f96307a8837c9b43fa92628e38739a18b59403119c4376d98837e9380c863f38b38690a17e5d285c30bc1ace2870d167a1e8b98a3d25110b1314c6573069b4068994c1b09ce8410c96b981787e45f29d0a9dfedb160321b8943018b40b1947e53218986c321a194c21630bd86524069b44fda4858674419151d257610b41ace238600fb2b9458572374589848773995dd3aa27e8ca1207faacec08985aaa21736c869205834125b9b8444c3c9689c03d704544d73b1b02c761085c4f86321531062093f0c49c2a12ac2261536874646b0b8342318938545f221cfc3a153b9f39))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000010040000000008404000000000000000000000000001, 0x54151000055d5059000000000000000000000000000) :=
(br 100
(k 8 17 0x26cca208a96c0a1707c0d0f85cdc166230c2c120c8567cf607faac511b95801138bc8e82e51df63a0309c873e3f1f10c7e190540c87728754a3e27313901711a18b44e53aac1e0a62139cb486eb15583a2155a061d49159c81d0e43e92b20f04e9b49078580b15ca8d8a2e50796a2d0b0d9b98a58ee76a0822030c87c43885b562b5e52c5129208f0c1239826c50404b10c487658911a58462f02ec41e2e2382b780a4d8143c894d8f6825b2189c63358ac4643ab5dc3d846b5044e4d9f809c8428568ec27227eb0421e7944013f0eec29b53ad86281570b02a58ad9b26cae96673d35)
(br 148
(k 9 18 0xca0113cba308420222068c6a11185e420200b2bd8cf0b93c4b96f7006c3b39e40c257d18942314b1180223568e1e39492f250864264396c222fd2d1942631409e4942d32a8482da16a9872652097c17fa4a68626108787e6db1195121fccd9ca133981fcafa853621034ead8491cb685cc3b758d948c0f96a3f9d0933a1081ad8470aa1630fc424124a888808ca252b90a28a148422021a2840c727280626311f094cbba0190ca73a23fc263f428261698ce84ff16b98362d6d5b026ce00c264ff29c3ad47231573c542178b6744ae29601e027133dca96c60073dcaa2530c851251f8e46c7d095c4862341170b0c4ee890c8acca588c52403006c23107f8e4410b431b42d0c80f94590688ca22b411044668865dc07ea88f796920202e6d1236a081082f6232bd83fd9bda9e3b9ae41068593f7427c8acee069642c5a8af3d0e0b99046176d2101250bfa4f2bf4a23146dc65f00b0883a12086530a9c2227c9258c590faf8a25602288685831dc808b5ba9d3085a017b1861fcf568880045a7fb07fb0b34ce9fda11ad47b40a787c944c242088dec2b08c583c1890eed1e4dff06061b068a6193152a4944817313284db73c940307fb31019948ca6892d1dc191685fe87098f28709b9944240d32a1c8c8704ccb9ab60210446b5168511691d7a1ccf20ca988ee416689a180fd85f3db62545d1262ed4b0b04c7111958e2a211ab05)
(br 104
(k 8 18 0x16a65509047c2a0ba26745a55a2c994f8d42c145b3682273288b8362b05690a1208e8f80b15cd83451b726c1aab9f1254c042c802b6190fc0829e78342d6adcab4049fd213c22c23da7eeac0feaa889972278683b3609b0c3e9d430be65131466ca606b3cd93cb1aac2f935546e4045745d6c38026b2189fb16ab4012788b18862301f1806366a0bfd0d4490c423e6210d4216592d80d0b2c808373a4f3f1ec060113c347b00a74062f900d4c54432d4cb121d0be865a90e6ca70e29856c42fa180c3e623f1739)
(br 144
(br 176
(k 7 13 0x9c3fa5e0fdb0c0459164fc7ff1f30d2c0ffe1fd1f6eab4a5c33bb097eba568ffef60b5745fd2b0da590891c7c1680c7d3f63ff802030c6022d51a7604eb513f1780201f302d916e1bdc5fae6ca041f3f0fcbdc6ce00c3b9e0d9245e7e514b0b)
(br 164
(k 6 14 0x214ac1b2948e061d3700c861d0b00f9430411bb5d0e745e27510192c272192c645c434fb94820b8988950968d89c7c0a8bcdc8e4310c0ba090d454a271f0d)
(k 9 18 0x59158777b17f4c22d31ba40d2890cda1fd518982b8b0c25915a87544dd62ee1a7811630be40ea140d3c11a300d445c33a547e1d870da581a1654a27860981904112d8d8f82f45899245a09fe170bfb0e26cd43294564e0ba1d2c1445c9e2b618992c6e74730190a9247368a3bac301b427311d448c669ce1c062100fad6c531121c1ac313865812880dacda08874b27301a983a871390de47c0d1387c024306f9dd3980c3e47531b4ca36997741f0e904cae223870cac6230054c33622e2c83f51e6888a643499d0061d590bc2eda0745a2727f94d247e96161640696b9a74d2021586c5a0b02c978607fc0f90ab3cfae60681f33e3a10924365918d1fe06b9b28ca1d2ff496010b884339597fa211045c369f77fb681fb36a745d7497ec2e1685f28e16d886ff6b5c93a1f07d72cea3258581736a0964410c93e7c42ae8bdac008bc2c0fb49c38701f90183fa31ae4d346020a99a2e699d03446011d2a16327ff040fb02a69c16766a782f43d7a380277064efd26e8b42c593b91d3f0c04f4762651727eccf0089d82c34feb133721cda9d2185c1d069b7b4278b70c272090dd73a7b02e2194c2ebfd5f369942c59164d24e2d29b3c3bb18b40b17c8b29f8636ac43bd66e2618c0fb50844a3c3758989b21b296422163236904ca6aac46d0b0189d0b8bf611cd37131b03a0d37258a2eb23b5586571317c863f13884961692349b4151dc228ff19e2dc48b4239a6937130b2ba0c85d8641610b3866d25924ca8e07ec9e4737876b0d286492086c309ec4c5f24b064ba138f626d725f59b8030b938cb121d08496da173e2fd)))
(k 9 20 0x324224b38dcda2d042230b56c3b2c0c1394c0c3c91cca16b71b8d8f4140b008686d2f858f59665118b89d27b3800a989d3ace7a2382e2f1b0059e65ee0188c171b2999c1a06ab81a2d110b1302f42052b86c4a15cc64289ad585e6a30b0132b81884fa162c8bd9a0b37b70cac6108ca24592fab832ad0b87a46210bd5c031088d7f6308bc0f911b5e5c38011387e13b8c3fab61607d88561858dc8e07de6b2c00ccb0e7a990742df4275e9f48427130f48c168742616a557670ae1695f74030bd6d1cd3a30b02cdcc52c054676d02a986c0cb5758ae163129c0fb2d89c468e09c0d12575288c74169888c5e3611a0ef52c226a3284626d92387f63505b28a5a3b08960500d7b05259b9880184dd25118a5a3807f8093dec304c30e020d2f670c206e58c40de4028d4ce06ba164af42ad05eb257872e9e846ac0b92d560dcb06d5635f68a2966e16a64226a0ba9446118084c5a0d84f55567ad22942b4709c4b6a7a3280c4e25108ef4616129b9a4770ffe6ed3083695b1b854f42d9647aad2f08f48211f91d5a7af75133c423706a7e212f5d10e6510b183446110b0102ad22f188ac0bf3c367a1a4f4af2c4b0b179b)))))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000010000000400008404000000000000000000000000001, 0x54551000055d5049000000000000000000000000000) :=
(br 144
(k 9 16 0x16021cc0ef40c92614192b8ad9c4917c9207e8be59a3bb2f0645647690328e0b0e62dcf10a252405f4590cf9699588404274291801139596416fa031a40a9a446778913e4d41534a4de82b8a90c8c06369a0064dc747588895ea3854b203182b729233517f64a978b46c215e854da6f34922770acde525cb3cfa6f0b1080a4a98728842cb247031588c2487fc8547ec32a06238731064b207d85156a38a45fa1bec52da5ce9ba45697cacb2a6124325f0b14a92da2f9874dd21997d4d8ca115984623317536a10b13d429b1196c668e5a3a008741d008b29a7310e230e8bd1e7cac0a966dc5b94a8cac535e875843488c069a5ea99769b1d9f350ac46431f9bc3a3e978c46c570ea7c6a6f0fcbd3623fce3350fe1c5e9b37bb8621b06c62c29b910deb607d8fd361d591468e612c9ccad248505f2a3459586cb21da53b0043f126f4369a11d0e2d589373c2e23802d2898510be80358a486d4c3f6b87283f52a063f0bc386cc405965b5d2531a4660b18924465a9f1d37)
(br 100
(k 7 15 0xacd4048e4301d3d109a8233d60a9caedcc2ab3786e628d36caeab0ac1eab16a0f23959b89fa622ac1e432db0addbd4e6b2f02a3f0b998772156c0cb2570aee8f42c2f4382c4385816e9359b18547ab3e07a777b9aaac04a9259c1351b83d4b0a28aad5e6c0d8954a6ac231b3)
(k 9 19 0x15c4207f84ff15d74462fecdadcf49b1bf451398933617e974d467689224a490d83661279a9e8e60749a5a012b07d2b4717eb794813507374a2d2f40210d7b6a2d4d0b615a8949364fb21419a9e8b207eca3308563bb652cb03f76e8e2b8ae0323a35f459f28d6f4a7561e2f51b324726441879bcba528d3505116219b1493d4a34c43364f52f68140316d621e9be66d1aa536d629b5994962a61e6e2da94522b23974c405662cd0320c6c2b9b29658c302e58626d11ba7b415f9adc5cf9adc5669db5194b4cdc290a48e0600be88e08f0e5299030a2374ceebe9580642ce16d1da7563744e07f8df65b034d82bd71b26cf11388d36061bed559a8dd19852c6a2094a63f850cc4a42019a4a67d0510e9bcb35c9ff298d2466a674dad2c9e81a9487fba065916ab81a60c46875d984da6a5f299483d561743167028368190cc42101a0d2a8762a99ae3618b49a94aad4e2d87a3b797996210295cd310be227472b988e61ea46046a5710cd90619108d836a600f995418f6e42da860d5cb9051252a42fa173c46d2c9dd0e6a284dabb03218833f891281e2e6241894018fd2a5217fa1d8a6aa6018d8526776a0c0a31316d49afade160acce8e789a95c0144a0c83329095e6c0181f2656755be86e2e55a98051fc96f8a399dca157cb186fb5b0a324c2c1a246b3617185365bbd0dd6a81c2a99062e6561512057d026c29b2c88e3f5c8853602251d05e9b03128fca61d26c4d7aae16159a661178568e6a158bcdd56d267ab4a11e86d5a420f55a9b291bc2943ee570280a15c0fb591486c0a7a375db39f)))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000010000400000008404000000000000000000000000001, 0x54551004055d5049000000000000000000000000000) :=
(br 147
(k 7 18 0x420e5f1f85f56964467a330f02300ca38e17eb64327a47cb1743d371d00d9e810043cee4317b2c360e1dbc50a1d2e87c0e6206c1dec0ae2c526212d213027124d0c828808c935ca3a009086c19024ecac7e7206af40221668591180b379425034022f18b4a0c72431908e4a4300a89cb8a348e43fd07464f12f8e4041d808023f5d83cf6f)
(br 116
(k 8 15 0xaef7148c61d039cd0e4d01898ac51118ec6f149da2105c888e0b3788e66ba022686667d91c426f24c1acc1c150c821910d5a6e920906b35a90f6bc42b569948c0401328cc578915e0c8e0e7a108320737ca0422525028333038bf4de1a5e5e83a6f78ee88e99265aaba0b2dca41de461a9edcba29c045e5d9902ff55a5b01d328c5e0e760095c013295c1c6a43a516c2b0a88464a1084040c27f83fe6b515d3d1752382328bd42188cdbc3a1581d6ea33d1bc86ba8e284a1032c944f45169f68d3013b3716c6a4d3984ff65188fc03430e84ff1585faf15e808326b1447aa52393fcccf115af40358864565e430d2969)
(br 112
(k 9 20 0x644a37c9663d5699ac37b2100c3249852b802710aaac8e463e8cc9a088f68f5659c68197b152cca72fc9442273519bc5b88a3fea3c31491d24d4cb3dc7e2935051232d328a47f8e1099c03f48e5a152198e1798c0c3ab3468bf4d41d96c843aa12e9cc0185a71900f91f908742d598bc1d17e9a883cf0b6071ccf231b69086010db48cde75b91cbc522d9cc8eba15036430a805a71de457378deee174846437c95c12294905aae1d1b391023532b187941acc057a1521021069c80acc746ad98355997d19663b1a178d472210ea08322ba18547e1d0bc3239108750524231f874655982464091a877142fc88c2a1d1f9d8d82396e7ff3b568f657065c73cbc967c631691faf7148ba7b07e4231298c522f93990a7b2b9bc53476224905966f06cd4440a4b4878e011780a4b42b8e321bb139113860121962210fec76d506b86225f3e008bc3917d8b2de4352b80d071a1621832572ce14e4de26002173e4095c21459764416721271c6ab300b48b3b74c9674e0b79a51ec1f88cca3b04a4566191b691284c430b31)
(br 72
(k 6 10 0x4d1093ec1de0a884a21830a4f60bf4d75a911080807dc194452661991835668083eae07c9f6b58507e40ed5fe8b2688c034ef65e5383619428a5a7211f214040098c465e377b5d)
(br 157
(k 8 16 0x5a3b17e8bfe16944843a16b9f94271fa243a2b109a8697b42874573e13245d2593b874d3ad122e63b23944ee3bd1908c8119cb04ed4e1e456dd51092e8357288c8272830b1789127c97c062d110ee732515b95423b9ccf227c8ac645dbc8196a893c9cd4427c8162fe96e97c567652de1f84cca3507bb12d099047e120b10c2d3f1c4163a510989ce40b311f0958a494f87e0546b120d504b27e2c8e9d83a01218bd4432058ca4162aaca41d492d39091158a864860af64f6513a535865a723a49ac3395d0c42a5e8e0a9d2a369882492d39371c437c9644ff248647e72d2001810587f40b15948b22b09f48d2a2723109056850b4d2130ea89c469448a8fce4625d2333)
(br 104
(k 8 15 0x23149442896b59022b1facdf4d31482c3562b786a417b15908b21fc97dca41158e95616bd82c2b13fc2633058fa32520ca243a2d810a4afd08a8833d23e19f2012940826351ff48408a4043e56762ca24461f0a44316bd99a88010fbdcfa69c87611288b669a8a0dec2b4842117e93fc0467288ed4e27f8b317e8df2f613fca4cc3f22c043646d25388b2096af46989faad5c8df04e5ec520dded165617c3fdd8b1ce506163da7cde29158e7269ca442f749f53876ab084a43297ca5bc2d26964be3b139cbd82cab1c84ff21691f79)
(k 9 18 0x65074827223150a45e7eb3056693959de87e12b4a0c162f2d166690e88ce41681248b4852c9fa886213598c8917b17ca416944843a01cfa14dc3297c22524109803430b6f304622b09f663a490453891652f94dbd99d2b360904dd9c01a1859d82b1694534b34139474133f17c3a169f909c90e2b9647766132cd865990c322b13949c87e6e31ab09a725908a345b2c8453e9205a113929ab348731f96d4a5908b0ce4167631351f2cc79158ed34820a6cc766b2cd04d46f158566f09a6ba46f0557659355984586378ad34ece415ba534264120c5e76224562d359a856235d965d2728fcb415514d3947224731a9585a288b73d729a07f25f2f3cb7858192f82a5f631e4ace4de07ecc769f831d251392e8545a9a3a2bcd55a5c83b05ab464b2b97b0320b35853b8ba2905959cbe827cb3c5ff56944f6726f05a653d9c9be443d86527f8cca4e407444d4dead19934068e1cc2203ab4683acbd207c8e72f2321447633e5a66a0fc8f6e672232b1bcf24a07fa191d2f8441a9c8bcbede164209a04272fa0b0cfa209cc224218d05d23a2e8a4f239208748513b33701)))))))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000010000040000008504000000000000000000000000001, 0x54555004055d5049000010000000000000000000000) :=
(br 80
(k 8 18 0x3da14a379d694a654e3b06acb993feaac7a1d6f663771d8cc0a3d2b165421dad835213196c1ff51610c214535f451985340ca634610fed3aeb6e866560685cb6b21a2ddf3a13d5d0bc56591d8776e304a5743f656944463b0ec560aa11965e9f170382e071681574c4151065315856051b6d9d1655a51168862f531445a1d234d619022b5b8c40e1d1edd62b0503130a46f2fd3a6fcd5d11)
(k 9 22 0xbf056741fbdd16c19dd0bb7ea21ff04ff636c96dba2f968843a5329cc5eab0c7aa0d8421ff0c7aa1fb1fcb743cb7f42bb755f218b9eadf81b0696842023a1690d5a8515d0bba1d532961196134c98431b08c67707fc53612f0d42661244ca01853b8443f63f905aae0508a17743a52559db4c3ba5a307e40ffe6ef997a8ca51aab28c4fe82bba0c994023a52c20fca940320fb435b15d4a05dd37475741528c1fd05a628397fa18521a1ff1460ff2842a4ea9864b652374e0874a07fb0814262f2e807f6bb8e051a83fd4aaba7ed05089d47eafe4a47699cd02f93ff99fa47d9bfedc07ed4e523b61014a2ba0fc8c5ec42807baf3291dfa3b18c360ff9485a3b1d53b08ae1f9698ae73489325748dbd285bfb8ed566694984bdef0c3e8bd8c520b45207d808cd6c2a0985c4659995324203969f46c0ae58d45a190180e01df4465a108c85657038ae425f03290d0bd66a626834a61dacd5d427b14a37c89fe2309e5b6ca553814f76f322b86cbe0707fd4abf028fa528694f742f81a9432b652860691ab35290807ba09a64ae5deb04603b72b1854a2f0ac022b8154a1a526a2ff05a79adb750c5d52ac54c8d2f884261a0515d59e801a18a60c5097cae521a00accc65b8a55c84f30694f4661abc1))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000010000040000008404000000000000000000000000001, 0x54555004055d5149000010000000000000000000000) :=
(br 92
(k 8 17 0x9b04138d529a9ebdd16074a6264f0904c250993a44135318e132714ef53e365229906031ab885a25bd00888a68d790b6536327f42d0d4582f05e6a2248f78b6ddaa1676f8ef23285a9e5d2903fc118b1b05a4317b754c1a0694efc138fd660916a985e270d910865b1f8045e270191c0ff99a7130716659a98b40ff1484885b1b47c89fdca20894db8983894b71484516122f3111629092b0564f29778562d288aff2bd3ca4241594a384f2b8b05e012b7689faba076f)
(br 98
(k 8 20 0x994ccf7e1d2b8d4210fafc6a57a707e4270080dc6630d8c61fd959c8320e899160455c3a35133d00401130042a631e8c8ae4e428647e010ac8e18130c974993dd5a70544e458446461459662239512998e59b2c5faf2360e1084c4e150d99461a9c9c023a3527586a7430740a90d346aa2630478e1f0314c06010ece93ce51c17e8043237a7d395599d84523d9f01c2986c1d562901d1c7a2fd006c306d84527230b0c1c7b3f8e4280c03270a88c4a6a5fa148f4e11c07a7c709cd41b1c82a1f599f1666b1a251d15ac4ec430086cd50fa2c9e8f82214325133838a42e07d1c4705f2e71aa4f32c20e1495e381f3914d06bd32accafd55966431a884ba652cc7464576b8d84e1b17e26a6720e15806c2761c9481df7179f31)
(br 164
(k 8 16 0x19ae72395cf6d60e2b33c3229d0a2b07e9666a3e1699c2923e38221384eef32cc94ab8e65759c282fc248e519127218fc22b335071306c0e9c90d4c3239cc25d59a189415849381b1293967ce47159d8f813a4a0d0d7ab31425b23fd0c3ab33289c6c5d099943a09888c966233b04e94938fc4c2a193d8754c1e7cb378819079f0732393ad4247e652b07cba3a0c8325d1585fe659f21378b82b3305c4e76a32f)
(br 90
(k 8 15 0x1ba011ec34a60e6f10c6f7d5e8de1a6a5f8ca5b11288cae64296d6203e49a3514de80e6753b3195bc4f85fa38d98441d1ab1378b67100cfa0215351d1910cf22759004ac2fce6f319b3166354e833ba0207290d46a9582af60216ab4cd1c530194564e439134a60f9138acde13fc6a2fcb1cb60d444f34e29b30b3509083e17e9628ded15bc9689c07151d17e3f0e838348c19651b)
(br 174
(k 8 13 0x242ff02fd072f0360ed604e2ff09c022fd09038e40e41c1229cd4d0121b338a49c4a391d9f3642723827392b2796639138ac247c6f6d8b80d0aca57a724f5382b4727828959cacc4915a794b38192face0cfa4f8681a7d210901012b3192b9663604d3886018c86d675e0e8648306d349f662703a32033e0f8e2989cda83092de0df9e13067d0101901138b4e434650e8021f49672ccec6f238bd881f4295e0c9a8d178321b06d678e6b13dcf4e0e2bcb)
(br 148
(k 7 14 0x2742406af4325a30472ee9d56808022e5215ca414b75a6029d0f84e18b73b05c199cc8c04269c2d03fc2e05c5732f6b34581d2d29ab43211808350e9683f009a9c86949662d58e1d5994a6424735e9e588ac1f352f0250084a469d04baddc598507223011285a3a11b28bcccac1aa2ce58e9e8e043c7598c8daa6af61002b3352f07)
(br 106
(k 6 13 0x9e13d504e6b118bfc6a76f60081d1093c34ca2715f2037e0cc429a01019945f20c97e4019d2913a1f3093ddcb2004a4469d3347)
(br 178
(k 7 13 0x6c10e14f412571dc18063a12436123532ad484009eb58d6175307596b33286a83138741fa0689819659f5ac269201b7e132bacd3a0f9084263fd8fd343a1db28d85704ff428181f20fd1f81fb2cc8e4f6a1d135307)
(k 9 19 0x5e1793c7a13677b01fa1be4363a06d7a0fea0c6484a21219c1287ee7a44cf1243252094309c07d8749a3242022b4aece110659ead1784202524189a361d31d4c24cc10efc250a1d1701f199b4d499d558accb3116100853d6ce63e2796c04673e398ccc75ef60e95ef6d58b10cbd06a4ff0e8ca44260204ea23301898b421190d05a1a9d1b293905e2886f911c08749c35066305abd570be143a284062fdaf4a42149ec36a27dfb9829c750875449c16aba0409ca42217851fc882757bde35300ce2b3509441fca0c1fa2f27cfaca002e746658509c4209e0411b353329f6fc14b0ca342097b1ecfa135b0d42603f426a20a71c22e659b296c7464328b4640d53eee861313c18108660d0c4e13bd09cbc194d09fb30ca189df42700242ee190d04e675e898654d241301109a6836fc643e8345e1307c9689a3f3ea889f17d99945af6168d426b31388c741182a9aae3f4084eb3408ea98d838025b138fc3665004bc03f4325b2f1f854ca278504cca1784f91088f6435ba1fbe89c2753bf004352f07ec12e77b0261500a88ca66111d31c328fddc220b5343381130cd3efc612c81f19c8ab47e264f8527c5289118e8913b8050a00d689bd9ca380e3520c9a33d0db4134e5dcb267351adf6cc00486cd5a1b2c85c74138843a1aa44b366021703128610320fd5fbd91ce4768e5876e6100423812b8771c2323ed326a0e0385fe7a09d640ece11e75887d418b2196755956a629b32f3b)))))))))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000010000000100008404000000000000000000000000001, 0x4054555404055d5049000000000000000000000000000) :=
(br 90
(k 7 16 0xc89f7e570067d0e86c0ddfe39ad847d3d9785f76019b4627d1cd843604fda0ff45aacbe9c1ceb008e417113286b4e0fc10e427438380267079a20ef33e01fb2f3c838281ea51c9640d9c8170d8c604112179022a76b6083c365f7e4ebac0f732cbd8652cbca7c74dc3707c3605044b22e652f3d)
(br 72
(k 6 15 0x2193b56a497cb21f030d81406d5ca23ead04c040a523ac6c0620c64951f49ab6411b21110fa23388d94c5c1b65)
(br 186
(k 8 16 0x3e170658a3181d8a4e6203008749a1d88c06328b24e6899492421dd5a08018d9c8d4ce194d09cc4070e40e36fa0ece92903fc6d0a2703814dcbcbd3280097cb3da3a2b96c1c5e109c872064e02ff950294b9c4d139c81c6c1346d7a18e29c80d0cbd018745e07482bd091783272020e5845e0ece0bf34ce3b048e42f170281cb71c8a41fe6ef23d8740481d6c0e9c81dcc0a3779178611289cc479830b61085de586f4392cbe9ce071c8e9d8210b8bc21831b07506fb9e20d6c0fd328d427d8e46c655903bb)
(k 9 19 0x3e848909f4b2c3b26b438d53c438d50ac24d03661aba141c44138cc040306c5cc4170195c369a520e22704b0838a43ead410cc923a39944b2170b2a6810118c9e66004678ead0c6542e52f60b76f0a254049a006f59dec821d371301ce513a486476170786f11315942e590260e352c80eb56f1084ed6920386c1b21084de2eda8267063030d814a4a12b88807e83dbd9c2e098070e00ddc4a19108899c1e0c0e49c363b89444ca0e089941402fa139880c7477e2858d0b8622a70701d82760f04935110b8c4be0f29002263b039980d94aacae31832360e2231050df3a01838cd9d4c0987cc492590cd957b028d837fdfad48267004820702b583d4c1386c223e948e463da2ef4c0e95429edad0e6d8dfe7b0281e2c84dcbc358d892ce0957e12afd8cec03dec0c73a2104328335b088839da211b41d4e0f658b8a6413e8094e0a01c053dd38011106c2e11a70794f6a2c41769c9b8de650ba2c1f92b844afd15c3a72025ec1c3297c05d87545feab094f1b801218310883a98840c391b8845dac1f0e0a4e40e6b07808809942100d2202050929038191294a4409474724291010b8140fda2558272d632874b2053707a7ec8096110c111914ebe111b291283619504841fc8c4cac133c1894bc104be114f1c94e386e17104ca532f0f03bf7396baf7929c4116c4e365902e82310ef68af0bf5841b13c58cc42a189ca45bc29b8d43a267295a5))))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000050000000000008404000000000000000000000000001, 0x4054555405055d5049000000000000000000000000000) :=
(br 98
(k 6 11 0x1120e1f164763a1390c6d774890a0809c0c1fa0e014085ff3690875240599a319f30d5abf17e8393c8681138d8068e809b44e449b4632bf42a4f1d87144510d0dd884e623b2b)
(br 144
(k 9 21 0x2052a873782904922cb0e5605a3b2b4295cde430d1bc0c7e63ac462431bcfc2b091b138f9ca6f0d93e19311ac3617eac504369c4bdcac70d9bc4e562e0b80cd62b05e062b1f210343e0f90e76f41704e2e1f19e1913b8c5c3f0e06a6186474f0d09f62b2989e2b1f2d1d2f4561d0ac3a158756aa201ad4825905a07953e4aa043a6f03ec222e8aca464861a019aa6a958a40fd33d5a3a03ed641d03f4b203f6c58e1231c1a3a07e87dcd0406ab4e682ab2180c2232a60e89e7709178650480c752a6d10562c70d192adb61f179b42d0e9b71cac842ecb56a034f864340d448644233c653c6f0695a1c068ccf8eaf4873981fa2101a9a48083a89004344eb1328a23b169b44f018da3e4207ea087653018746c2080d3ebd011da4a68c20b76a7c2736a54ad68834ee46ae368fd2a42298e83b9f0c4c23f0e81a5318ae8bc53068761d621610e1a530b4faf5dc4129b5a48da082c70e20b6818220d2d8da034e96c54736393c12872d1d1900cb6075070c3fd904241fb08bec4611b90c4f8e0ea044e62138bc5a0d368c262035d1b07)
(k 9 21 0x17216ab1b8194c274081443475a8b80a1a15aac1f98c2a652b37059d802a74a5161788cca2e00ca404c2560087857e8b8fa074658abd118b958253441b220941e533137d8310329ab912236da482883312985e741f894142e9a5e7285c6257e89231388647e172f433b4530692b9421218ac642b29a4808593ce52483c471dc652b178fc864729058f8a60760c3b9686f288303218c8530e8593cb208c1e577a9202ce006535e05205650f6ee02566127a389fb56158340a238f165188c8c74f490d9481f87c76c252148c4927d6502d320c88462bd2b0a53c650f93d8e0e8fc9fdb5e2e4a1ecdb8e06f2806531dc346414e380ed8f6994ad24042487188449e0762fda3b0cbc624fab0039a3117ed86335245a8180434225e16034bc2fb108f68006fd623f2194abc220a647fabc941e5a430b4320f018761c707195ca0f1860329178fc1e8e0da0a063f0c47e03430b0830329832b6078885aac0418f2b540a03d848e320e03862bb0c5761606b103c563a06310e68587aad622b0108e5205059dd95240715803312685fa862f1b5d6f)))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000010000000040008404000000000000000000000000001, 0x10004454555405055d5049000040000000000000000000000) :=
(br 176
(k 8 19 0x6ca542dbc4565292872c84259116f11201a0c86da25524da72871c62162a49b445bd04833945a5104456318ac42294490474bc484570616de0a391bc8615bdc2d219ca389c7cc4830be401b184749198020fe5275c4967291c4030e5917fe1275c265238c42870b084a41c24b18288b798a492c90207ead40c82720f0a8628580d0ede9f09988829a0180894b7c1a7c820314103f4a5bd2414b7a88fa984f829246d199ce2fe82c29059058c45be0c7241a653e394d0923308b79047200cb24947208fa983c6c031f814e896c32062120a24ce925909ca65914c44e42a20d12de9f317d)
(br 94
(k 8 18 0x27ed2241573c486197480fd21ad54c1b4d15d04150a2b814342903e5b48b183fe0d0d89b5c0bff861b7581a4dcd95608820081d4cfa1097c361c2c2896d222fe82c5226d74708320a1d8c360ec1050aea36d82ff130ba738c1aed01a2616cede1654c9a0db7eb54e80d4c9a07ec287e2699ca55c0717f504e42116a0cfa760f816d76f0de72672ba98390b9bc7c840bfe822523908681433205ae1a428a40fd133731)
(br 164
(k 8 21 0x256f299f8476f10c18721183252de0bfc866f8110b687d21859c472138901f5a3b04e067d0b806a61dfa2d512d95c4158b5cdfd418c56b94c94ac532085d7642e278aec2ff030a42e32130570617106e44312ebc3b7858281d8973cfd421920c0c3c42c4a2bcf2ca84320b81a389f17393ea68392b1397c0e715443266058287221150cc3320a842e098fc067216e2298b42705570d0acc21304241732b9bc812b1b512a2064562d031f964ec158fc0676512ca39c8f8bfb02c2fae0d578520f6fcb17640aec34466609abb11b7994cc131f03c169d57ea3b3873014a22e2d03299f41a0416d448b87c5aa67d1cc510fb885434e42b0782c2f8b948546610afc5f9398540a1a5b3b37)
(br 88
(k 5 9 0x297b02bac8e0709a7d034b2270215fe160ff1596e134701c9a011ae547e7d2139)
(br 100
(k 7 11 0x418081c0c863e8925f033390602c62143e050302d055c1b60c0c0141339f56cd32482ff0570c8e1a208525724868c62e1610434373e0867c92d62486436597d00c0262a7c0e152b8075715a4868c617fe4f926e5b40d4c2c83404ca3f7d8739)
(br 80
(k 8 15 0x40541264360da672d34a66707a862b0a8690a02a141b5a0e058925f068a602067d1bfa0fdb65620e158cf540d03eb80b289240cfa299f57d8c568b4a2da082532884c040e5292a123005039240e0c463690c4223413ead8032687d4c1a7d676f0caeead2c8e936868422fd8ad5afa0585746a60206d64190d288f84d20858043e5b2f924b2159d0a259328b84c158b22e6713531b49a650a8d90a2b0f8655a150d3339)
(br 72
(k 5 9 0xeb03fceb7b53856520be46616c4ebf917ea440d199942d5a0e05)
(br 184
(k 7 16 0xa82b248662576218b5389942a720f892baec2ccc13144064489fe6d61391f124066572a7c214ae172a260e0e40b368180815010d2d47e3e0781a1527718841d4c870c92562e583194b6c3118c2521242d3e0e6f7d)
(br 200
(k 6 11 0x4030d01a990d9486d4283409a7ec6fb27fb5ca5bcb16a8364fca1406018df2162b80c168b27f89b4cbf60e05)
(br 208
(k 7 15 0x328dd8864ee0bb0a08c20161dbc108b852490b964726b84fadbc1e1beda6c2820982a01e98650413018646d342c0ce650e26b11480cb2d880d060f00c4d841c1900ce7da1350e73019c8144110e6672e2430983c2a438cd5c2c87056c452168ff632d883c26a761070d)
(k 9 18 0x1ec66850695c0a45946c10680d48a097ec146103fc7f63da8cbe52de30c06e2231bcb2650211fa487f24e657d2988c2a2986808328ba082e3889a985716946e4ee0b59576591fb8b5441328b8699882030d8b22f3a0645ccad1008de921504e02fa2096256134fa683982c07ee68adb4926620864565f248821f2f925861c2aa650ab4a21cc0c322d288f83fd7497c56a1568bee6023280401513147e57169445f219330d2939214632095c856515c5f24a9083321466e386084df9b1772720fd83c17c9ac130ad1adc1337ea8874a8586c0d0d9944f34d515c8fdb71968c6fdf9e183ca447c8a5a20f05066148cec5320f0b0d51482b280db51199898e456db81eb71ff5ceaf4e0ff08509c362fd4a8210694d24379baa720f10285d537898666500c348639a553a1b3e934f6069f44ff0660fd5aa9e69c872d736b794887bf099bc5d9c84c7f63780166b787226167bb18b13f6171c41906c283fe0099744e439a9a840c8941e422731c28ae27fa1542730687fc5713f543a25210aae1f199cbd8ca0e2c6570b4920c1a1cd0a920d5313fca5dc48ab8af0a7b9c9bedf0c13ac4d558c294d3b08382e2bb2b5c2a4937406fa082036f3e948418e4b2de0f410064e5932be8085f3280c361339488b858de2d0a5e29f328144c0358dd882118b43226035dc18debb30c4ad36132855f41c1948ba45a0b80c2a012b837e81944036d17dcc6d199cc64a4e4190264f9018264e21956b8273e2880c0ffbb070ded)))))))))))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000010000000000008404000000000000000000000000001, 0x10004454555405455d5049000040000000000000000000000) :=
(br 144
(br 146
(k 9 24 0x3313aa277e717c2a36a8823519d01858054c48e17ba4f3b8cd5a52bd09c826e02c327728938f82701858363e4f0a24e150194846593328416272c9b868be270b24f9318cc0b2cab57d4c5f279dd5a330d165d609370101fe8642fd170683fa156d1396e0b858477b8b09cc450868150d0111c0fd2711c26bc475cecc484e0f88e372880a9827ea849b4061a06406471700616372731952240186934da2a653144fb17fc32ad0689c040106802da9513ec949582ee950ab4b207d81fa0b88c4d27a3ea81c172fec5ff2916459679888c0c59b2a4903f54e245ff2708cb2861cc9b126d08c020c32323dca981f229430a80c07ad950d85144b2238640e7fb0646fd0d2482353034c50c08c56596d0028eb55681a98862c824bf637c80c01ad0d00c6d06a18dca831834054c861b5f09f62480f927328686c2731890d69f4e835b536042ff88931072c89265198826d268da18540a8194c4336a460409510d2843e12624061f270a843610be4061a52ae1449e0d99868e97abf21854ae6195c15030d07d043a7e29ae4566514e043a314e209572487466650707534512f809684909f65924de8090c5a2c8fc06bd310e83090ca45f92387c9c2a758ac523f010d14d3e1d018b534d4170681a630101b2a3f3509d1727ed4c9a0b8349a032918c284f1987fa1a3a1f8a6491d6c90cb418d4d0c812d5711)
(k 8 17 0x27718020d0e81a6a5e8bfe1703f4ae7d0e9bd04bd068ccda9216005f49a1f0bb590c289cd04368340464088cb291c0d03a0d190d8fca48e1ec4fd2909c12443a076fc6410ca586476145e0ec8c2d71f61c9ad6184338606822320690c6c910c8321bb206c39491cd53c039cc741d03a27d8c8f6613b070b8d846737297d2217e4e6321a3293c32894302327c85ab4be490cf0f9f43f9568e908c90c04310fc0b010b87cec324e0321a0227039f024d6151a89c5f358ec378d42cd6470cabf7a443044861a270544e321381cf80901328dc375109c0d3d640b2888502108d4762a0af122ff85964064e429450c230189c7e27c1c663b1d1ba5))
(k 7 12 0xa96c7a0333804462095cce3119a182739997142a5fd87401030d10c4e41af40c627333a98411b0087418a189c3a0ba0c253d0dc5074820109f77ace13a0c17bf008cc0143530707c2e0f81492835393994d3148158e652509))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000010000000000008404000000000000000000000000001, 0x10004454555405055d5049000040000000000000000000000) :=
(br 138
closed0_20
closed0_21)

private theorem closed0 : ClosedState 0 238 (0x200000000000000010000000000008404000000000000000000000000001, 0x55d5048000000000000000000000000000) :=
(br 170
(br 138
closed0_0
(br 152
(k 8 22 0x48b6730f8b55b4f3bbd938fc027899d2cba489dc5621886ee65008ac4dd5990862b2d994023db7370aece1d073a8272b12c86761384eea152584c0ece6a01a25021b87a37c7673a8ffc1d3d8ce7616c210ba4404e243b73713dd4641c4ef163d8281c7a372784d0bf8a050cca260990c6a321b8f46607389dcca150293c7fe238dc0a4f2b04c9ea375090244e8246e0a29a0c8702260749c86323d974ac966202e864b159ebdc133d9749d0110c2b07edec0e4bd5991887b48360784f570782a941f370f45ba654b724f570fc321f068289a18bec016dc3ff2e8124e7b77805dc17d84e3a01778126ab20bec3a354c89e123206aa54c9750edc3c090c83c0a63ae6f)
closed0_1))
(br 166
(br 140
closed0_2
(br 152
(k 9 24 0x38cbe37066bc11ec938271f8480a8ffad5d0aea8b1b832ad219426e090322a0f5e721b82c632da257a0b88ca79e07c86e861502cd21ba1a3fce44e9249e75104540e72da2b8860b13a886534631995e4d1a49c2aea6a21904bfd3d9026e4f0380ed20f670eac23c7553a1f1c53aa21a50cc666f60cc9ead693d07fd348762cdc3d9c8542c312181f927b4828488519e71118e5a4d6c70a84939fe44c0f2681e0503abde4ce3109c6a69b05edb2850270a85f2c18b01ab9d50a7b3146315330b0161b034d24e3f8b072045985334289fc0a16bdb26e72ba09876350dcd23b1aa189ce47f901ccfd029844f09d84d272f20e6bcc694759b8247a051fe41e5600be2d252ab4b20998a6bf59b81c9d817b4299e5d351d8da911b8356303ecda7656722750a3513528ec6a858dcac1aecb483d9c4484db2172b1f8637b159dda47f90c6133db48286302bd8ff2778b0f4ec2433f4566e15848560a1bb647582daaf6855d52824092ebac6e5672f2021e90c02370d41200925ece66c15cce86d204c1fa2b3387467098a94a2b0e8bec1557c8ce06da0be63691d0891b1f9ad0cbe9b57122d20a224e4d256120c834061515a6b259402536f65d01806bef21884d3622542da1258a1b0b27ce8ec190786caf5d0579436f)
(br 156
(k 8 15 0x9029bc1f038073921aba540a1da500cca6f1c80e5a34b34062b360385c39430290b361d3793c5fa0da0e0d574a8b21911a18b49917fc7f360e40184a18af65beec9b3a93c434f8acea2d690f09a661710c24ea13d0c14018db8cd23f00c9f962a563d363fcb7e583e170f46e078dd9694c22d0d6895283f45a990b8753c8b34812ea169497b361872e3dbd3e4a3950c5a2bc9)
(br 158
(k 6 12 0xcb1799168ff2ea05cc5cb0246ac502d58ff2d3750387f91d4165fd6981c3f64533e8242e0b6f)
(br 168
(k 9 18 0x1400888544e03f5e5379628804562d0ac428740a06233680ae8785688e3c1d3cd8b1c04560ae6cc2046031ebf15da9ca063c8e8b848064d9683a8f257503387d52051e054e8047a2203fe27d558a3d9cd91580baa69004d337028f42c3c47938942a231b845d489138744a2b9b0cc8f51334dc3a1e837b5338e97e5b0f8ae049c5b0f9dc9e20ab43fa37010665f3d16da51e4f0885b47b9c227a41010518502051b40a02161226045368f750d29b12e5838330fb05d4a2690c65f01c7808491e754da2c01349d444ec16845d41447e6b041e051e406054d8229b3c88c133084e3846033c8c24f900cf2beda09a480858be051c4369b0b15805631586c740155abe063497e6c0575bc9517fd12308bfe895fda8020d6d0041a0f91d47e275281273d84042c0e34824ea6e2603f018085ce2150b6a38795610b2749d157500c6e770a23c4c6d0b8db8e030202e0bc1048a8ecac0dac163049742c0e3b876f0343e289b81c760cc9e3b3a9f61dbc36899be0427e0afcde3b2b2d01fa6f4f821d3e5d0b03eac29bc04bd0d80c1f241bb39)
closed0_3)))))
(br 156
(br 162
(k 9 24 0x213f38b9405b781e54414aa0c1ae7c0ad941164d67506ca97c24284d72a5f33d5abf9f096d9060e038292a830b20cdc444c4108cd72a5f3781a4b359e42c2087c2e0b87d3f2121078cd65f0b8992cf2ea058288283259be5805288fc47f9ffe953384a08ce6f7286c96bdc9027fc4c246e05410dc0b9e25827172c64a087c7e65b501cb2bd0c80b06e7120182c096db24c50b224dc4c531ba5e68e217c8332f1848126e86673240ab71da58a83c1532815110d299321180e2317ce2af40d428ada912410b9443e2303aac076ba542c42de388549e6f1943c461088edd2c07792500ede09f9801b7b2a341a1b8881e8437848ec1e1b0692c0eae03dbc96051d8966e249043a0ea20380ed53893fc461e8483fd9dde6960d03b3992131e88858b52497c4c0f90d92d4cb41941e979603039066c0f0980185ae72d42130fa9f540b0fb366c37058883e3b6719c1a11072f15c5761baceeea8b284a24f03e194375115280d430b179be09618150cc4a18b45e6e22c44cadf06839c88623178140e130b42c85a58030b2f1db381605218098ab443e0a0b20978ec1e22258ee6c6280d7b6a151190cb62d0905b11895080c46ea12c2cea155284b03e42c03209db08443f16834561b01874969e2f3935)
(br 158
(k 9 23 0xc2112900c322c86453c67710836191096848890b854ea123d32c9aab1e9aca5a49606c84967f906a050da18651fc5825bc1c073a994968a3281fa350ff235053a86f6d0397c2e05104be4b5085c4b6dc48d454088281c0c6b0b924063e861d03a43e4e26f05035e92c0f92d1caaea10a97d020f9a83e5f0abac15a410c4732670b06aab3599d2c3e52073a9f8e2234497c12411e85903ec2e821f07a07da08fc961f5b11f61055cf403851ab086f0f848fc1635d94304920b6a18a811410183ca8ea7111806debd2501c07fd0c24ea3a8280320f183fe22320fe4e21919c411f81dac96862562a9898b52982899353b038af5621948a66d0283c0cc9f6bb4a858ec0a529607ac2163fc8866507db82da1829844f92f83c2a220ab380519ad80f616caad2ca652274a1a6610b4b348240eda80cce950da19090583e051e88cec3a4b22de45fa5a452b07e2d52a1652ab229d52c0e20ad42a4b2282e075080a570336485a46b3093feed6d8d4d24b1760a718a626120b32cc84302453cb68113d12db617f858e60e7903d16942084b6d5645348857c0b2fc1c8a790ea9e127e2999436e524884bfe862ecfa4310a5968214b34aacf207258d)
(br 152
(k 9 20 0x8cca754b2fc5f77b64713b8826d2c856745f90a67e1f63570bebf3b925b4ea1f06c285833759a4330fbb8662c1be43f32350b3a82e413a9e828726702a04dd0c63306153a01c54b633cedf8a63f068b2031f835019c96c96432aae2edae8b10a54cc2b947ad173a4083810c583e545b1cb081fece85b911fa23f754efb93d2e4e67122d72388a369d91cf5c5795b7990520c9a7799c9b2a6919c05fb9ece27f40c3930bb5b654d2ae15c0e1f39dc87f93dbf0f61473053b04316a325a756e3d10a9d14466a3051edbb49b978bf2cbaa14a61fe52cd2084b2d24b1e81647eae21eb1b9c9a49517750781fbb85da50a661b815450c2ba14ea1c9021235951d5ded286269e0be1d608ec2fdbb098bf672b7328caf206e3d0790b4aed02134a96ec17583d5a1e42d6ef760baee49e349eab83751ae6dd764b09826370b07c280785426d36e0a874a5d93a13b9338f471813b95183fedc140d80e557601b19d8dcac208dc3999714242ff01eec84a7b041e024847ab709a14dc5be083c260a4598695a50c20ca8a61b9d105cc691b9ccc20e5e4b8d)
(br 138
closed0_4
closed0_5))))
(br 152
(br 158
(k 6 14 0x1c0af3da3d3599eb3609ac092b0ec570a30824566b492940e054c80a4f09339a94a3d0f6900fda2b6f00292190d8fc2c05cd8ad2c4dbc8d46707b492c025a4d482021575)
(br 140
(k 8 17 0x1d428c29e3b529da5e5d82bb09d81583da0081c67364f0243647c8be35ec8d2c814790b3826e051b5d072d60963b48ce094681fd4d94502721d8b23b308c37b8e9b793bc8b050f2b74d8ccec7905ed2f2ec3779338246133c1f6528ec9639772137ca7223bc77820a029203e7b579c9d814d40b3aa9e070f73a071d83fde5361e0494c4e358d4641e15c3de622432852d4dfae73b79974f73615cec6e7b67308f66a052f3d0bc373904fc10f528ec0af2090647904818bce31a7f9)
(br 154
(k 9 20 0x44b393c87c390f817cab8843a969a17818588b332680c2086fb5163e158ae210ea69c81601a1bc9d80e1c4c63157f834ad0a22476563f429c82f1f03bc8490b35a443716004e474dc269ccbc721d2181d394c9981c8a858dd8e8d378642603010bc8603077b0e456248ac4339330181cf201470b65f56a38dc3b239f8422b02c8307e8855d029a7a2680c3e03b7806360f11c2ec54099e9a7a1591c1e37d80686018a89a7a92ba3984291319245b0198c878e131f005320f26998374b3d75004061b138e47e4684c320183502930a07c9c023a31f3c92136f1c473272b3fc8eb2f0021f0160d3a85404744e722f3781ded4a00b3ac2c4851448ccb22b01258e9120a99bd9c87e5e034703a15629cb7c7e753781c3f0f5d350ac72074e417f546163213158f40eab4e5b2137b0ea8e6a024309)
(br 168
(k 9 20 0x5e1780664da0da5e69138364981bf1423b011f83213731ce76140853a030a1b40ad8269510826e69d1383ec3a2b391241e06532956d03332d25f2f1a49c490dc68320f4681e4e2b07d81d91c16de07c2832d25e2714b6e0ab6064aa348d418fc1f60066472b62d9bc724b126251ae64d7d1248234938d2492086cbc298087f2691384eea26462481fe8d1b9a4399d01937b1a655a06da0360e0625a35349dc43906c0bb6abc64820d2f03b2f1c80489cf638cb48c131828ecd31a0e50a710e9bf356a1164e2f39731333cea6963a3426236553a36962ff3649e259b24f9902c32911cd644e0f8507e87249208820125a35b4843589a0f851097a951b2a098052abb468e8a80a6ef579d6d5023a6b36428da854335e6b63829387a0b0a809bc4c01de2150c9389c68d20b1c9584836031d864d20f37869238162d8e7507836baa5af0de190d838de1b9d1b402821f08614193c45405b8869a414bc0e83c641386c0cdb03f454e25ec78d00c6f711c88c4e4f2b79)
closed0_6))))
(br 168
(br 140
(k 9 18 0x1da6a87f69e42a2c5fd7b802338ea144c1d42c6d38021e3b16e110d8993c144b12d2867134689e0946c59b9921b3e8fa07d96d920906c275f1f19ce223330b8e87d11db8ce59d538c2992568253c6912d292c0907e49e375283e34840c8244121064823a022260a95a6e70454e28a98b61f488640c4c14f43d198268bbf7b83d01198019f59c227bda761e8fa176fc2946c13483c1f92137044d23e9b492bb34d38db11208111983f5c44c14bc05f2bd34a9c7a021e13aa71e8087a94dc64884044e922040400ad908170f044ddf41be221e02477e044b29ea74e85c3e079eb7cbf3cadca52c87e4dc740a09269014f25815bd740744c13f322cba098e884518c96614dfa953714ac2767207639638ffed373a951b6e0992d9cf26fd1851a1b9e4ce5e091cca826a516c465e790507c0a02a9c7a39015d9f)
(br 158
(k 7 15 0x4ffa040a0882c660e0e96e05058a99d36230f02c22232d06c2b2c93ab4022683e2b270a8040a168f090b51e2575034150e8851e051d9381a051e4b41b0c9585c2a131cca21e958844f05270908406230f046364a6ca3c2625750af7da410ba99c568f4b)
(br 142
(k 8 15 0x9505e3f613918401cf93e551c9b0a964aff0d29259031180fd1375032c2133a99c731e0080673190d8946d1f80f901ef802ea37c0c153a96c040312b687f42c842d1780c1656638589e9cc3e338547cdd382619edc3389aec7200aeec8cf1e095f4a65e16de2df1c136f3a8287339538564aa486f64ea084a607ec2a9c0f91be72da0ff502954d9f029bd1a18e9f2526cd9d6c421524366f39bb3b)
closed0_7)))
(br 160
(br 162
(k 9 21 0x5f3c946a5f17cae710ff44626119064e7675004dd1e9c4ae30adea8c16195c2dee3d132023d07f9d80fe95d843d562f924142787f60a611dba83291889b501834ae232712858540a00c2a0a4f0fede6611bba89c383b1194432021702e6f911e59d59a16cf4ea6a1857e65509cd3ca23d0a277b532858dc0ab147701b53282c140180ad89849e41a83cba37029d4042e13c5432316d4241501864e93a878240415651b8ea192dc954a650503d171fa7c3d07ed9fa021626221ec2217cb21117035442d563d80fb049bfdd417fc5c7ff5c9b898faad1099479f10b2ca75088b8b11778ce81f17099ce247927774a2b632145621256109442985fb9ef2926280c5b328c8284dc4ec4ca3600b0c2201f786097503ab51725804ca6eb22b1516c06a505ec44901bb6d442098841f24e02c4c120492d24fc0105892650cb583f6a51acacece458b28e43ce18d21203c86c406e50113858aacf3ca036a0fad21501139a85feb94be351a5445634c1808020f1507c8668c8ac042b0782d2c6a3a3a8e4ee093f15c3e1242d2c966c05d3bd62605c65060d0d817cd89f53675ad88cc3658880832a24058ce20d2b88c0d6da24e22226314a6029d07312920d259f89965118fc191b09828584936986733bb28fe1cecb14d8320d036d5c4ae1f9944426232526c9605352f0261b690490c89e19c8930e0f3c832691a83c54032982209c502864943996c4626014e60b1965162b5c335013196513854650d1a83e4bc1f874060f871a9a4ec61979a46a0f9b07)
(br 138
closed0_8
closed0_9))
(br 158
closed0_10
(br 108
(br 150
(k 9 24 0xec09b2194a06344232021b18c421b1d02119018300442394d842391903350044d8e50c14a0d5a2101190d9a877235e452862dcb6b2f49a07cf62fc8f6293b9b27a84011d8b886ba3201273c141886ee3e13cbaee020549c711a210d4346e33221a80da14ea6cb522533f083025dc0c5b05c447232002ee0b8cc1948b50c4fbc47e399b8e4be061a0e6850a2d0fa0c7ea626638d42646ab46e9b032058e6f172b41a6b2181f63f23c26831f9b8ad031dc685c0564b13047ac351a384c61a3a3c7b9614e292e80cd83f611350f0a43ccfabd1e9b448f83c46098640f0c9677419331716c3e03298282605014a4ba813c96988369107464b22051e0223b1188022d0523bc7189c89b188a49f8e6fb60490660f3d23361252221012bcfe3b383d969618e84b63b00b757e508ec743b3103e01731cc7a6e5b2b8a6830547817dd23a3c6e39311307d2f98c0c5aee00898ae09004d47f061dd066a3105490ae0507c823131fce874ee36478348f0fe92c1d175927032032984809cf1694c4c068440db60a42ff5184a7b9c139a989e67c03ea61b1306849bebc1384b6c5215c4c1b1189cd48e594f739e8afa706a62032b9341a279605c46124188c2e231e419060febb88177113c81279178d02e29030a4c4227d3725)
closed0_11)
(br 162
(br 112
closed0_12
closed0_13)
(br 142
closed0_14
(br 154
closed0_15
(br 150
(br 88
(k 9 19 0x7128ac0d0f123021ea84846d1d158c81ad759a881e2b3596806431085b21814f43c8b618141c6b078acb74c1be4fa1e6b9900e1359b990b4259d2826f60384c7417099945a7d2b03a6b109ec3ca52e93ecc1b2b47d94826f34fb4c9e04ca517662b090525d0f0d605431786ecc120e8350a05131127c210ea94123e098ad4a0f2cf4c1414dba44baed0bd3e13b30ac241351170649f0cae84c1cc414b4f2c620872c2121d58a5ecb76993c1c2b095984e3ec080727d0908038cdfd281e3a0501cc49d0295824dfef206814c61104d661217a2c2617a442a3f07ace1413078b45e2711f3666b83dcefca104bd93e0f59854741d4c1884c9c07d94cb21314d98bf3da99e402429ec36043d96c52e6a50493e1894ecc12324252964260d2d59e591fa98a54fd9824847456ce296dc5e1e4525f6609f607d91cac1ea5313059c65093b0fc1a91278bf2799c4c622387c0c4e93c137e520be53b6e652b1949e420380d2b0300c861559a98ee942c81ace263b108ac60a74ad46910c81ca61419288ac0987f4f2150ad4451078b14d4a1680434363f291d3ada64704803623100252474e8746266068053d660fc81a013389bd81f86acd3a17e8cc0e6ff5d39)
(br 116
closed0_16
closed0_17))
(br 178
(k 8 17 0x2721e281a065305c272f5062f9c510c4338df8444aa6269e838244303f456268540c051b00a521a0149a16ab57142c50c8da14434a89c2d4faba092405288b4069ab508e77850643e0bdfa18064119b8806410787f233575aa98067158962ae110d070190341858bfe3726803238dc143441139341b967889cd4297582e1605006651fd8ca2a63373b312f0085ad242e06b5085c4ae354100aef2b8189c028d90c180700aad0606ef0021ed19040d6a2201d0e0fd5aaac82e22d4022200c04f4a411370ba98a6621783e172903bc76117e1d0c9ed854a2542ec2053d883a2d716ab0783bc877d3838a400a19e806d06133d352918978ae3b791e40e13ab9f01cd63702aad3e4f07c36bd0b95c0a1846436ab9f2909b3)
(br 140
closed0_18
(br 174
closed0_19
(br 90
(k 8 15 0x291d075e80c66248fc8219a843241356f218160319ac84319059bc062e018b4e90185842448a80c2901198c964861a0df6e945858647d5e8085c190a88c349c2d19994861883806434d1349c6f118b8d9c8b63f2f91c0583c7707a3818381e3f0d0b80f3884504cc56a380ff23b042c140b298340a298380e112d909040403884046a651f81115b69940b1191c046d2b9ecde0e379aa08067d0fa5a51bb4d104592f85404233303863148de290301fafa026aa6088a41114808161b07071b115c23861647330d39224031046601f58ad4e8183ca28ede0a20b94661a1bc327237878cf6f07ce82141330281fae2e028f988eb17f45c1a4385c319d0ac16c375999c8f43e07372f)
(br 192
(k 9 17 0x4622d0f83e2fb08fc95369a803388470c6d03fe9517c80ca61413e18a227c89c0652092fab86895290c8622989ca61409148555ef4bd3690ca22ff8b4069a168547e1f00b49f0d620961070f83f4070f8265504318b463a6670491c1bfc0d07fcbfbb25256198c633613282a65190cccfd37e82373c32f4231dc9cb60215218ee1f218ee4e1a8e13cda8919868894313a68820d18db404a42c80e04c114bdcad2a34d3b82ce6ef611c1c6a371d86eb10ac066f4700cd476721bcd71661b08f4762210c7fe22d24878088f856111d82a38032d9943c3e39199b98872714a8441d9c83c26056f1bc11350f814761bd1c6e3b07804131c91b681e7e07fb37d9cd023e62061844c6d168016f1285406c6211b88826720f03d9c1d4c3b088dc0e3f19c22af1cb7912621c81655f40e545044ea1038622b0ec1d4ec1028f55c3b18a846e028841c4443b04e41ba9fbc429f07710d2f)
closed0_22)))))))))))))))))

private theorem closed1_0 : ClosedState 0 238 (0x200000000000000005000010000008404000000000000000000000000001, 0x100000000055d5048000000000000000000000000000) :=
(br 160
(k 7 15 0x5b2c9d42c122f00e128f32cb7872d45f613055c85e013bf56e5908823ee27e858060125ba8968c753cc76965184c8fb088251f9a2a822b6731dbd40d08e582c98ee0bfc040a0f4f0140e0f5d)
(br 156
(k 7 16 0x1ad424bd160b113a8fe8c76018bd2d05bc8f222268112d032ad18063b198bee42f9c5345f23ecf235c50bda82806792e45c96bc80c14760288dd8122f5b81f69b2507f38928b8661aa934c443ca2c225a01ae4c65e0a12ae41e5c02b441a333fd9a40f250255a85c06b9d509754f)
(br 106
(k 6 10 0x3ecb4c631051dc587119a392cd12fba43188c160c96512d0b5220482ae5542c450288a052584a16069b5d)
(br 90
(k 7 15 0x1e9339a5c3a02d8c8a4b2f9781c028db94921902c1b0ba280e3a5e552389d0687c0e164ae20d8366d2d02c94832292437d9cc7e254b1246f4445a4c9e67f92955d41a7aac8922f1f92caabe061220fb6d2d9245f0d0108e1e1b1785f1e552781a6b2f8087e552f8049e63030047e731881e470bbb110747e1909f2af0697c04228fc3fe5f01aa80e47259b)
(br 150
(k 6 11 0xd9ad5e4b4781c2f28c1b1783b58072f3a9a8886ac14f062a13ac78bc3c31bb97caa4b03f913abc8d85e632387855009df9c5e00ba82f9103ecea118095497820f3505)
(br 154
(k 5 9 0xbe17198c43e2383fed9a30f38e0f18838be0d45017721e46a23014575)
(br 131
(k 7 15 0x160703e1fd858481f604adcb7af006310b3aaa4b31e4b0381f68e0eac65106964121647931ccee39944ee3b2308c66070923c5f26118241f72e12c360fc0caa410de88344b590b710b2130f84aa526234f)
(br 142
(k 6 11 0x6b1260a677bb4c8f2e350b43f22da88124834be5e06408b42e3f0d98831131065e06ce26ad40a813448ec60d010b172ce933a48c5a3175)
(br 108
(k 7 13 0x2e5024d13cee4606c7426358fc0a63230129e0f4bae47e05032d03fe0d2040c29914470617b509e6fca074d76ceaa08c04131e3046a0f00e99e42604d268b2d4f04609168bfa799727dd85f010493e3c2d0b8051f462216ac58306ebaed027931)
(k 9 19 0x634ea3ce965a2daa35070090381ff96220d98c2382131ac63110684e2c141e2882600c4c1c44b222adc2607093dc11050783c8d829144536f4fa81cd51c9145a3caa0881191288346cc60a5f011a9072d8251e4c04e084881a387823da762f91c05289646b315bb90ec8e910894473a75ea2e9307f4248b0224f9748dae4165c970fe4923a4b25f975ba8c22b9074260f11a3988aa01114fe311f806445a0e8c526d4095c91d9ccc91176128f5c8440e8e238265e84030d8069368ae41c6622874661b0507f221a088c41a6700a060d38b3fc524069180f22b68640333ad5246d0899b18f2be24b9432833956ee4042f5c831b55e829a75e3880c46090880e050ff3eb9720480c460aafe900ccfb20184436b19a8e23200864e3ca1b830bd025c8074c0e0bcc41423760bc02b6b708fbd19306c45c67191d1968b9071040e0d5cabc040127ed7266008f8024fd81372e3a3124468a008bc01335c83e01068d60c8a0a0b646027efe0889f603b9436450c83e440788964be021f1704972a04c4063e048d534d757f49265f08808bcce26008e28aa312a8a060d888b604dc88c03119c5468e07fc36032f9a6796887d47ce23761140c71b511828e25f0199c2226aa17c0702ad818979302b888c124985ceeb9a300c0f0183e1fb1798924cf438a23e8e0d145d22f5f2d08c9259068084936818b671b5068d61b235503c022a8bc020f3f0c4022e13118f0b))))))))))

private theorem closed1_1 : ClosedState 0 238 (0x200000000000000005000000000008404000000000000000000000000001, 0x100000100055d5048000000000000000000000000000) :=
(br 160
(k 8 23 0x3f81c3d038582a24d722a11090080215004713fc6ac7bd3e090b051f5022aa07352a02c4a3a0e129fd0356268263c7d31474aa2fb01b4d1f80426208fdc41709b9c8926371ef499617dbb9d205f6134d00c886454288f5fc37a203805964899feb609399c417d86f442c553b83a010bdaae42a661fac40917d868297b240d15956958f056aa770bc01178cc2b321607054b02c56058ac5f61d3ccd82f0b5d0751e478445c0cbe80c942a0bfc2a3f0100d36aa0b91a063f3e8e63d278a829465d5c8035502ff9f47806320b26671766d2dd4750f)
(br 156
(k 8 16 0x1f208c4060881c0789151f82e4a38cb4e5718a9223f4d074946c3caa80c250a9b6072301f786912190880c228a828340d1b8d122488288864be45039228962934054a8d52454348d43a0e4502a710549549197ea17d09731088281caa1f0220a8d98d1b22970c82c0c0aa36ed8a3afe2457e7d0584844aa310d2f071088f80d520a00e6611050eb146a0126e66d65e25065525655228d60e9d464544c224ec1e4a3f33422ab1ba8c4c0583cf54656079b)
(br 158
(k 7 11 0xa85a944e5d050141d1e338ec4a35c982c155513d2e0a058552e3b9b75158560fa3c0e1180cf402253b1140e030071e07471e878c127024ba0f5f1141256154fe2a2d1b050d40a04512d60f0099c8c06097569)
(br 108
(k 9 22 0x3d27a8c8e23bbe404a988fdd708cc8120a864124beccc84ec1118f1a61247e08f42d11d193c220137204068d335fcd30466f46117398803051889fa8d36a06676c11e890d82ad81fea2415cd1a4e0a895fc2508c4bb6af46d480a5a138dc912c8c97d1a03265a94d7a4101aa89e8d2ea3c461dc0c7ac16b1d84611975326b058563c1b00c2c320a00a5513008a9cc19035b19aaf05a645fe04eb6320afb2604d2665828254b89974d75e0b8f31054060b1888c0311aab3a58318101954732cc99626e0471e2ed60ba13cd35aa8c71c5d023d31118d78f43c3584c8c1e0325c18a61b0ee239d04dcc064e010263496639dc1e5a0ad20ef3113259380408c2a264b3170ed8ed1411804b1558f2e814150b02a4a17015f5ad3f2a4986c9fdb00c131a068263b6d9182462d295338e9ae1f47b04548293cb20b931ce3dd914e7c441043fafe6b418343624c766b0fea0c0c12d26a3583c027f2289c9e22b3c7e2d029a8ee4af20e8aa771565c6fb2113042e0f026bda45d58a6406694b9b)
(br 150
(k 9 18 0x1c23711ece5647ea4caf1783a8a228ce23e6bc8aaa26894063a01827071c01f7b588a4b0f8063cb155a3c554525958939104803450088a09cf7a894f4d4ec0dcacec261d99c24450091325a8c78ae2c67729788a2b1d2e83a6b25839880e731d8445139a8454620302f1ee155914ac0fe8a9251aaa8ae6ca90a8b4aa07268d4268be682a232a9344a0a8947b5f1e361a91c36935549b353b038dc0608ec42a00f88e8aaab11478691e311fc5a562f0bc4a151d4d82505dac556aa92a66c06aaa61e38c1c2308878ac0f038c42618b5a0cbc8a079ac8a073f1c68a2ac781c540f09809ca2a8f9743fa280d7a0c41c028220aac88a21f07fa1f72f3b741516812e623892e959dc9c630254552049149115c5975cc3703968a201c22411db5c8978462d0f026030bc88cc091983cbddc0901aa8172281d442f33155301c21c0cdc3d06450125a0101b94ab5e1a09117e6dcac263b0f81c0d488626e2703d7849620f729ac0e134d134761f0781c4d0fa3dacd46c4881874fe350686c2086c6a0e452e93806aa0f1cc9a020d954262281c237e0f5293c5666a8c9e4507b98ac686a11855163d2e8b4ac2b6abbb0403554b05)
(br 154
(k 5 10 0x5bb645615955ad9a313b2e81c528dc164d398ac3c123113)
(br 142
(k 7 17 0x47e9cd462b02d2ea31582a2fc723c98066446fb6a8aa2466b72f04e56136c854f6641380c1a5e1315988dc55358c427ee88cc8e0d5d05016f709bd572622f1e80231126310b54a44e606059759ab106816627749006ef7ba7cbc5a36130502aef4f8342c8e6a0e478145506a03038be4c56161a80c566b449ea288f0b029885607233b)
(br 146
(k 7 14 0x45479fc01ad438c98dd2e12e911114367f15062a61b0a998280a2323c0e8e1e02a5ec44794c4e2b2e46e26be80c158188c2bbb6e13e640faa1e930bc2a4c89fa370f01b54142215922152daf84466127a2281c8e04e684a2b0a81107158548a362f0bc8a2515a9988050391446157f0043a05530888a535519cbc3c31339160e15b10b)
(k 9 19 0xfa0588cab0d81823018d9fd6d546b0199c233f11c563c1edf954166a08cdc23176783fe1505d121b630167315708dc4d4b9cd12b7723a0936e1e00dfd12450deda34162283cfe1bd101d0e0f0d998341d00732cd05f28a3d0781e455b1987e0d20b8858a8fe89228fe2a3329835cc01bd7dc1d0cf48cc441544844aa071049c1f489258e118a86b49d1198d83f2687ce7220d8f50471088a80e373353038888546c16061702c741b4501c2e831a0d090500e0f0aa989aaa00e110c819f414aafe1041e33052a81f82afd1a7d533f848b85f04aa81c341ac0e0f28a5c779f03055f8946c468a824a67916e1e099525c9ab53c9120d0901aa81e8902b6e05140506d2e5a9e406aa8a0740c987a1be5e2675b03c9a24b98244aa2039247a110b024cc7f06a551a41039147c74239acce1ef300c457245015725cd58448ea2088240793412bf9513d1ac232e0885c79d89200816150704be85925208d92a3381f2afe02c1c1e67891d046da2e1c4751e9f0751e95090fc3c36c441138170e92417bcce36dfdde670683fd33a3c743c074a2fe0d05034a20b8f3b228fe3b079147d065b67f48b3dca492706828490f128ec48823b07a8c8a0ebdc1e0a844324e0b1cc34163472a3c0c3a1feb8cce8922c088a01b348a3a07834120b2283a4507b94171a0a0b9fc8a156b5331)))))))))

private theorem closed1_2 : ClosedState 0 238 (0x200000000000000004001000000008404000000000000000000000000001, 0x111441000055d5049000000000000000000000000000) :=
(br 166
(k 7 15 0xa6ac567a1708d27f6af843fb1493c2e459b8f424233284a771f549d82e29528ec1232d56174ee98bfa09370514a0060ba60f7983f64f1e88877030e94a6cb41c6907c0e2d4f15b7ce30793c69294ca6d761492c5812050b80e9d0f814b4e73f0b6f)
(br 176
(k 9 19 0x419f4fc82032f5ae69ab092fe235a4de07c600721085e512e311b484c214d864cca47a9a2553d364d8188c14a941c3f99ab9bc6f4f1c6b111f781c7a0ad21a00652de3b0d34a3d4480c149b71aac7fd0323f69a3708f41c693e806192082b3c7187fa89693eaac85344d37e28771fcccfc460388c140228ff6c948f4144c350c75b0c14330de9ad202b7cde2604c141e3b629a444a410a18763ea9099e813430d5505f210b6d340d03f5c6fe3ea1808a182a6c6e8286898a85a9a4f2decd0380e2608482de230389e269aab1a40e6f9b2901ff468698c3655878241f0fc1c4cf494218b524778a44655054d81cccb2111fc7601968292d3f0d01c52023ce05437997224fe2c81d9e4d430a88657378ac341dc1fd629fc2a8ff4481d0c1403218fc771f854147aaa38c7c9a5a26161f88c3ea907812d1036950975b6c2aa5d5c16085bc2532ee9a5bbd6a5be0c882891f38c3a0320b2c46974d110e6222686d2714140f848860a0890c1609231355205efc49e867ff9872884a412d308fb2908b6f18938a08a6a668c1108477eb5194f082607f451afe5c253220d9283c570b3d073d41ff4c9fa3d090240f1a0fab2f)
(br 106
(k 8 21 0x265b2b71be553d45816b58deaf64df16db848ab549685419854d612eb6d83d3337430121529758126e1a35c322a86aac1e2bbe0a0f536120f008f7486152a849fc764fd31bac1ea18b4deddce2650c1ba193c26346ea185a6ed60a0687c0a0f6d84286150a5b4d606b85360f84aa8124756d200fe8293ee44d0b9549ed2df2945b7833433f89bb76f85fe1a090176ccca183415df05274dd5c9488c2907f81a2ff6f824dfbb6f0b)
(br 148
(k 9 17 0x1a23025a60ec3046633b8481c3fd9de111fef7f0d720a0f082770908ae4ec1148867a72e0fec0e1fed6a1288c1b0507b90194fc99db97c0d9701c443fe81c125fa301b62110cab5330680c22df3acaa268cd0c06114fc8289946b104b0479df34433e424aa79434fca78a33c83cd948524f1445a294913f22c4bc9e521a3cc9e52662fd6252ca9b00abf07fc1e12a7e5e7a601875222507bc848a7e414bc462ce708aec09db8443f5c83f412aa8b53611bb148f81938b44269b29668441e0e04852e707970a45e076680ff4dadc538605f94e8247f4c5e0711a307c422f4b9540bec4220e764d9547e2b956d45e1181c84cc2f830d2eccd2442207518a53fa48b4c3f7e4a0fa181fbb9ccb24b7a2e328aab932adc5a07148d7bf6a03407f849acbcbeb7210926d62ed85fe09030be6d4fcbc829db0bfce307fb0f85f1c245e296b0a6540e32a5d720707c2ff0b81f9de50c142c1709ae358834bc15361044ff0be5a78d6091482479c462c12290507e918b4f0769)
(br 86
(k 7 14 0x6b1985c1f05c3eaa7f4d95c2c9e1fc7e8625070e8112bec9542a265b6166b1b8520e114305012860dc14d70b552ac7a4f57038683b3d5acaa03f47627e8851a0a3d09036212184b85423d370842ff084071adbab057d8dd127b9666815c68910ed9d63b0a5c3b6371b4d022375236ca40ffa08524191508330b1b82554034683712a1210d2f)
(br 154
(k 6 15 0x32c127aa35587c170f8442d52016afb039af655c0f8549a431b886ac1e8dc10954764d1e87cdf2675617668483c11bb59a3f2b864b4ca430769)
(br 96
(k 8 16 0x1088c770a86436d9cd5d81eb1f7c24522a944322db90528c5705aca0f0d8364a1becc63fa7e4e63fab91a42077216c5fb0cdcafcdd108ad18ae37d9945a3a5262a6444c53d0701ce2b90e20a110071ddc8253f23d08caab80a3d088cc84093b8a40aaa1a17f61fe87f340ff454145e336e4e3050df62e23fc2ea11f04a188607eb35fc5883a053fd80b465884a9f93329070244190c154a52911b81eaaa69cc4a231be0aa52900bbe12662b838684303e780707ef92a1b220383e860d171113)
(br 112
(k 9 18 0x4604a18b42201f6048a4cc2286df068281a2fe8713f9481e3d678450e7d5cd304603a373c886511948cddc29b90cc3c245a2229d8b51ae41e8fb0ccee511ce297f9107a7e4268cda3723887c941b219341aee17ede6d108c88088241ad191a30784a17ec2f906a34e61e3bb91ba8d759484787d55c0d0fe2d0513128fe1e04ae207c96ca5423fa886df400ae2129d7f2308cca1346cfeae9515008a062c4c46120f03c473a06b9a1df84a2be41e0d0311b142301b7d34253b83c290a84644119fc065211571fefdbfe6423f86c7f4302a36132183c7f688cc1f222fe6e422ae0541e4a07bf812113183c0c84f4bc2977822178446c111487e36ee08c883fd790fe910d83f41b48908434d0bcc803e517f683fbc146e968bc030c889e44f518ae2101b541e220a53de76d320b8423f078167c5a2d836d426c08a5e7bf34211ff5463d0873407e88fb43d9f3c84806818fd7e4207f3d2266824ca2f67cab86d6e83d0c1634bf2b8fe030685e44322ad23f82a6980d34212303dfdbec52f02d1f1b099942a17691d)
(k 9 18 0xf4df13f46e260db48d24f10d9a468444c9a7a0bcf49fbe3e2f8547aa31722446171a53c08504bcf43446f0bbc018fbbd1a0d37235ac7b7637c427f15154364d0f9783ebb269681355178b4343f11a94552f11a951311826aa5c9df21117b584bac3303ecf23d374308c1f656f9342a319ba1229a373823fc6d34441f8f85c231b691123f8bc3fd448a80f7c4c2f052df1b97a965442651be2a6516aa86c88551c47e6f90d0da542f8d135ac0fa1800f4e4424f21a6e01a7e213e88cbf7ddc37d22bd15528b4a401a7e491329f77cbc641417f25e523ff5b849e143c23d1f4860dbb02978228d693704f5515df0f0436fb589fa3e07a533ed74686976069ba3433df1e833553be5bed65e1bb483e372e4f49e1e8cdbe71b7c54432aa343415eb2927c4421b74c682233b8ee27ea2cae6b1ef38377a8986e3b81b7c472248ab8068911afcf444bc1fc7c091b9543635a4141f8b4863d4687ae102b494a2ca12f0fab00fb46848ca090a82b6c7f218526e09ab06c89128327707eb8c848637c14097095622820f77c05fbbe1211ab894d1e7222fc8cc3f72bb86677115cb84347d011ab5789a937d2a3370aa46e523684a4d54ab8031b1d12a121a05bb2f3b)))))))))

private theorem closed1_3 : ClosedState 0 238 (0x200000000000000004100000000008404000000000000000000000000001, 0x110010000055d5048000000000000000000000000000) :=
(br 162
(br 108
(k 6 15 0x15657f915124e250cb192e03119524a6e51894446b41a7c592382494ce656907f61365a5c164461750d18144d725d373383c16962c8248ea96f)
(k 9 19 0x56284862b12898da9f15b485909aff47e21129781afb42282266f1be5c322b0527c13a15c8ac461a0a2c357deea746e92995bc0a1eebc1b134fb48416b2f170910cde218f8867f2847f518b1fea4dc273f95fe6f0544f2e2b0510d2e8910d64bb6295a4856135081f431082137a7e489378987c14bc648136842de5d1b45095ee228946d832259993f35d1ead619690983807c9c2a055291cada52e05978a0bd95e5cbc679f3b007d91cdf907659141b01f6470772d7b499c1bfef60e044060d2fa8a851c40aada41a953703426ce5a2c96caf9d0dd522b49b9938cfb2f9144204c428ad633ea59c0285c9c8a5d1fc8b563fb38841a6e5e179bc7b07250f08c4117f882197fead40357a39127940a556a0e1f9045c891947ef2171f0c6712b88e0c3f0655eb7d203aec460d0fc06891196fccd10683e0711d32fa89693a7b9bf24cabc7fd9708839bc7f749040e38cba4c2e0a30f6e943e21a254a3897fe810721fea51f1bc03f5844be6f3fda9544b44c170342e0f037cf8c1907909a20d0b87f21917f97c6f68994f74fcbc4cd176b1fc3228d0cfe134fc8343f17db1d99cbc1181d02921705c643f3799dd2810bb144c2399c26861d0de9f95a91c260a5e8a0ba4708b88e2b22e0857a73172fffa5020329fb1706a8882210697883408385c070d13250b00511cdcae5e1e0d851970dba7cc8e0e0bc1b120987c0316eed08862e25c4c32f33442e6ffdc8e7863897fe512ba04b4712b803632bc98c657c325070e941c9ad95c87338cf2e5e2bb7494251fa941c3c2c0f1da990f359782c1b073b4b))
(br 138
(br 94
(k 6 11 0x143a5912809b7e45d20a591704d561a79815bc0ca5c1441138d3523f86d58a4ec0c84cba1d170b)
(k 9 19 0x590c83a032900e7512a11f906790d0ccb23883494322e16f5658a19700c4a0c8b9221a160188c1596134711a19031ad1a53371fc3b760e8de1d10ed95251398866e0a2e20dbc3a3dee52e4fb2389946b1c74426e0e8dd1d27d83a2d37349765d8e88c2e1be1da51f6c734b8b4b96f2be5ad52c2e4142f2621814dc030a884afb6cb378688301926ae0d20c846e198ea5b387821abeeec1fe9bc14260590ced21dd8de931ba2494262e3782b9646f2e9f57ddd82e0b37b44f23294e7c14261a24b384932696d8a7020d2580da925ab882690684d5886055cce20689c27930f8565c5348a5ce26f9d050341750d124e0d5486e66e6378cc1b2e0544ea6179d1bc86061e2d884bf499b9648e2a4b671f11987d22171467414649d2253a330845dac1a6599d3a26244cc0a028ba74642c812b99c1a6f091bc161301f7615432f80f430fc48079c6edbc64155349453ac063a6ec965997078143dcb8b61e5d92ca4d2699446621bd83402ad9efd453da6e0687c334ccb92fda050907c32166a5bf26f671fcca5734882271f258424b0dab0272cb9a5c1703068792e2dd2e0a1f21378ca2812048ae1f04d5b599e7c036e512de6b2085c05eedbd267bdd0b3b1ee261935819318dce2260a0947f05296f1bc1f0d0260a2e1ba29642457378648aab2088a596b3b01ae7248ec14333e064262e0767514128b94c2950ab82e672109474171bed6752c8d1c4e651170dee2510a9fc4c920b9746437a1d242e96358662e4b53050bdf))
(br 186
(k 6 12 0xa90f8540ffc3fd09cd03ff21bd83c135654b381fbfc883cca3990c2e655d153e60f290707cce368240a0e01a411c4c61b25570702902ce165588c034d75752090fbbdbe4e157513)
(k 9 19 0xa94d8056d9acdea36349898378942a7d0b095ad2d741bb0e5c1a2b8ed2c2498c3e4e152fbd976aca1418358a7ba5c1e8e0902c12df252281a1720c92028a894de71b2d56093596b188a170b4140314a0c922516bd9b89ebba8e5733188c75aecbd1f0b3a897e87c0e810bd314807115d8d7be0f5d02cdf1482dd776562e02ce5a97f4e9456a712caf43e925481b5102897eb03c7fbc5047d5741bec7fd972907768ea123bc1cea291f2d08b2e591a21e072ce981ff5a4c9308fa838031f8796515748367af420c8c7e2e451b7288a17193dc8945490b1485091a38fc08e1773d627eb9c5785828ed14ac01b0cacb2328068a163e86f22380ffc74de6b5d07c366f0c8524e2b8ac88657323a743ff30dec2d3991ca6fc29b98fc2e1b6199486046455c4c1c4b052568e070ffc03519ad5643373b07fe7398603528ffe44766f043b737379584c1403f7267b2900a018140e735d43170b5da474581d2c3590c7ef62903f626084d65a97561184436038a48fa3521e5089c263d8383e0290c2a264107fe132181c64c759158b84843328ffcce7924a0443098dd2645f09744302a4e260a4903b980503b9a04050390c962ada0ac328b2709307d84c032bb45ed0c3c7b0704c56074701c0f2dcad0c489ec56264e4b059d04c16467c2378b038ec7fe09c776e5605094536c4b37338240c95ebc0a1b99da2031da292c9dd41d94b2cea0f05c2409ab074de15b2c5c3e0933052116f55a04ea0aca4227752096ab511f852ab2591cec12561d372569))))

private theorem closed1_4 : ClosedState 0 238 (0x200000000000000004000010000008405000000000000000000000000001, 0x115010000055d5048000000000000000000000000000) :=
(br 142
(k 5 10 0x2784c762900c8a255d0ee5939b38ce16df08c94af1e11c53820f69)
(k 9 25 0xa6b50188d06c5478a455478763c956241aee3bb751e456fa981d91bba4cbe19134bd9d50ad81807b58282ce6e52ffc3ca3c32ef06412a88f5b11c0908a6c502e0dbe49205262865c2dd2df8f03c1f22dcd25e44450844d4a404731d8cc51ef8f28f0ff88823df2383ec399df4432420856b020347aa9023ca5c171e49652f5ae332b94929ba630eedd0f9cc664a12291431e0782f7c0f9284888b90603085125087c79243511bc864a91185c027315f448f00ce864664a314fcb68f33aabf8170443f796db0f2d301c701ff170979d92451ff406a2c8f0e931e79da647b9d2623b623c3f6d308b58109e48c061101670b0027f22c19244ae920c020912e98426b08895e4d40091c4b1eb90f0fcb22508a7ec873010021a94e88026577033186a058089e0d9fea40b6321154ca015e8188ae80212949821213c16220f84c78987303088a4112301242790195c2c95c232edf07a792846170010b089af9c4a0f27ec84504a7847cfaeaa1065507d98d26290337c9e0f3388ae86b6f809540b03046838f57da91412273235a0caa0d098466bf8abf2c1d30664836c8f834177a4155ebb4ced8580a2783c26235b2e80977014bbdb04ad9740c168e01fac503268740126a99e21b0d16c6b1b2b823053995f44c60240a4de728575dde4d44924c22d95c89fa1ebb6082da6ce5a649820f23318a48f6712824a30491c471fd82ff37ff24212b9ec0d9315f9c5d473ff8ba110227ff4f51e6841a33d8aa2d3c9df9cba24554ee014f053569022f5498192daf3fbc85b010b1323b5c85c0515a60c8b41916914ab3209bb9b))

private theorem closed1_5 : ClosedState 0 238 (0x200000000000000004000050000008404000000000000000000000000001, 0x115010000055d5049000000000000000000000000000) :=
(br 184
(k 6 11 0xac7dec27958cc6ab7f50c1018f1a9d85a3d8bd910ce08ac040eb8c02bd2d0b4fc3486523287461a74da56192ade832550d4b0347e1d2f)
(k 9 21 0x1379a11ac5ce5d15821ae95b8a5a8c5b89fe7b49aeb9c2f40e692c3fb51e594208ae9525e9324fdc1d3b05e8e1f8044a1d224f52395c76466b2b290acae2aceaa442ba966a3345fe6088438b7a95d746311a4cb621abbd87800c5aeb0c5e00bd992322240505dc296b87f16f192c3c2332864522f2094c7707e4b584e805ec229b64878d787da08a6f2d240ae3b3d74e4dec220fc23ba215d0f174f6291793a5aee36519743d87c982f7bf71d8423f3988d92c31c40241178c949a8472b9e5260788c5bd46b024a7f43d9fa47791ffdcef63506c3252079043610542225b4fe85f25715ccd76fc1185c222938a0af4321b08c1e4b082424b5b08444490c83d8c2d90a1dac047111a6c027e109243393220e094712d65a6877109fc5ad123218c6512ea4c44042b33055c11595c7f696548741915808945768844032232ddc665d00844fc344950844a23b845426ffb2c7308ec86aa72419148b47e1b037fc23267b3ff949a83a78025d17a4cf60bc84e26081fef53d7ad54110f2585e3da7483ea16834ba2f48948d8bd38a69ea1f1683496073f1cc963b010a7241eee6a0a56f523b0a90f979a93c1e228e218016891ca447711067ec900a19a958282ef51ec351ff51cbd360a4d41c618a7040f5e4887e7b69fa8a40d81c3a5e6a0a1063e0dc10b8650be0bdc66529e0e8fd861f3f994aa3b0cc330b94a7958484d12884ba990f158517b1684eb9945ecac25b6168233f0f078f))

private theorem closed1_6 : ClosedState 0 238 (0x200000000000000004000010000008404000040000000000000000000001, 0x115010400055d5049000000000000000000000000000) :=
(br 94
(k 8 19 0x4e80b2468a7928c6bb4e85a4c0023f27a3ef6ce7161ac164a431acb445aff592939a24894910f73a385ec5bd43c17320e1290caa2ff2a416ce0385c0707a4c077c509457f16cb0b42d071163f2d6700801f5df0f04a7977d8c6020d18c5c0e171e2748e0ba763c0e165e03b7c3636dbe02d1492f8bca467459cec117800ceadf0cc71e1679838078b61b04aa676f9160b0113f2f36f816f50180c787f68cd6483d0c1a64955fc730fe929b255b81f7a020bf12c991fcc1c8f92f35)
(k 9 18 0xc915514bd10c6d342b168f902550850c52020b4aa1703807242d035e81a85a181d151c01af47e8aa900d7a0203e8a01431f85ac8758141b3f290387150814d48e3a0f2d0ac043515c3c36061a224fe8e17ead5a21647cfe2bf251445bd344b26d2287fa9a862281bedaf6d7a45436f80a49360507a742e16c2c0403df086010507a2af802548fd9dbe07c042c0116828894da4a1b288e0b039760b03a485c470386976b22740e92df3282cb22ccc88e07f5032a4e22b03c0e92652caec4903834b2474985cd8b2651547c9e68964ca0f2fdab92803fc0d79054cb34ce4b0b1488705258a4d402b0d2e7b798d7ad532600a161b2c8e8077c73a84168b49e889d0b4997c66c64eb0416ee8a37d0603208067f1c44b6a923883c37441283cf70e660e142492fb181802884c706063181c74055da09156c4bd08164d1cbc472f9244a12904aa0fb0fd52ae2c97cce00a3ad8ae8733ef85a012b88a22b3a484525895c564450b4771b4045aefb830b8b6f23e04a0fdb6cc6f28fb60a5c6da1cce1fb47dd05c0203930b2fc1e2742ef2870691c6b00a1c8e2fde490e1e16f5116ed7923a2b7c143f114bc824b1c4948e43b28b5d14925c06018bf647870d078f))

private theorem closed1_7 : ClosedState 0 238 (0x200000000000000004040010000008404000000000000000000000000001, 0x115010400055d5049000040000000000000000000000) :=
(br 158
(k 6 11 0x907f8dd4ead81e4d862f9dc0e5f9064920117293ed09054b8019d2d81cc103cb88847b92b)
(br 112
(k 6 11 0xb979b4c124f1ed1c12d8815a6133c5a64f7b653ccda4734d2e1307ec2c9e651111c1e04bd873033f98622b1328592c0cbca04952476825ec65258fcf2250b0d)
(br 100
(k 6 12 0x3a6f62fc8bd5205ad8141208c571f7707d260f54ad8bf23d8283fc01fbf3673cadc2c123d82c1fb15cb9521e8e07897518087f4c0b858d1c1972f11)
(br 92
(k 7 16 0x25c06230fe1b0b5aa5d9a5e010830fd85a58b42293e4121ac250c960116a4807ed6e3fb22dc83c87935181201fea37585a5c3f6137b5f0129311fa82e230b458680ff034eeb574bc92f26058160ff10c5abf0ca5c2426f6ca01e8b0fd858ac07ec2c1e2b21c3915268e11)
(br 152
(k 7 14 0x492732c8788b3db99b546230bc12715e9fc021dd6af2710480524b33a33954cd79048ca597b1f0b03c2f6883cbf3aa904cb8012c87a784936a5c66a4964511196556742105c49630be42686511f0b47)
(k 9 21 0x8c4a218711c239cc9246f6592b92e05f820ff23964595f7b9967089ee3c47fd13c4e641fe16c4c568e971ea223c5423e2608cb97848465543a4c3f2a9ccb6dd651557c3ca1d0d64632f80c423183fe5f508865c1312a8888da65102510fdc38f745e98ffb476184c44f23e142894c87ee1d26964e924be2fc38befe329248c5e21964929d5e818fe42124ca411f8b60c49368fccaf2511f224ee23ee87d3a3b87d3ae317a48d6771f955261ff88ac0c1f21164be61bba5d5c9350b8a587e5f2bedba1f116700ff1fd89fac16984546c30912c1f830d11c3ecd1ff5862c83fb11024225f8c6f61fb1f0bf511149d180101fb118b792188f744304812436b06958bfc5c2c2a48201449bf40056f464c1fe090f86ea1c4a84822300ff2ce19eca23e00944341f0097cb29d1718cae07c9a5858d30b9719fa608bf6c30045711a5c3d861f79d333c42a33d99e21971e60f93170fd8ffa1ed16f257d60e6460907fbad3ca30fc5e27c97c42e931b0c3e0d275d20931a5c5c2c9e222bc1fe0685d2e5f97da1f95446dd1e5023e509ad2c0fda668c2325a87a4412a8ce873c954863e4b5f12601033c9c5645738ce806af2e47c43008bd16ce4b491457667d97c7e519081fb098428ec31f1105a49012b92c2383018685f71118346361888bed9da16c1fe122f986b73c825dc711182544cd4c851019307ad8581eed4f0a32fe41fb513b98d86164f1116cae87f5df))))))

private theorem closed1_8 : ClosedState 0 238 (0x200000000000000004000010000008404000000000000000000000000001, 0x115410400055d5049000040000000000000000000000) :=
(br 138
(br 160
(k 8 14 0x228cc0d0b824662a804460919a2926109555c108e8056d2c2dea10834b51088d62d53cf0ccc555f291e4009ff441ac304866490684c23cb61dca8ca401068cdec1c1980df3a30085adc3fb7a8d717ecd43fb39f0c231ab4c122102e52e20ba307498883f92f8070b339e582ae09089d8ee51bac43dcf78584c011f85249552d5021fc925ff44331147fd43a4c521609fa868794e9c4c6a9291105)
(br 100
(k 7 15 0x744d3c85d4c3db1c8e1e11db1e5aa630781a33b93d8248f9a016ae424704d8823faa2f052e0a798a4213c81d32cd0b13229f3091ab8e99970335b0f90f6c1207078151c049095ec6ec890a65576068a41c018842fb6074758a580149671efae9505843ed04c9aec4949b3a2c0f06ddcce170254c3ac63b65576675745)
(br 94
(k 8 18 0x31da2e1a1d05c03db1a81a17c37ba2c2c5185ccdba1ae9f58e234403d2a131c5866f717e57f21c70cc3f575b540ff69815d9fe161376e68fec6be9c5d19a6bf12b0e4c0deeb153252db06e94d183f657e8bfae745c897fb9673b0d22a330cae91d909f6132fe47ff29053222141f68666351a440d8870dd652d31fd9d693cb3507436413cc842e07ee441d4c84a1fb10c0695138b47071ccb61f1c6d94be59a83fb0715200505cdd207fa55297608d8e60374899a948c12fe4a41fe8b1a25fc86a5fcb9fd5dd16a94705)
(k 9 20 0x28514460778a04030d8ae73a12ac187e49824527f12a441c23a941106521042c0b72b706cf1410028c9fc96072a458327c83581c1daa8d2401d3496010b338d41245029048583c84530da1ad6044516ad71411c88b81b4506c029a03cd426bf0b894363a064e223830ba440251531fc8020eae59c452981e828611d183a4db5493304c3c9067916d892d9aae030b05271492a84d9c338581c26039ddc51477042f30dbbb74ccc70585f2f110484f12081c3fe509046f442420c3fe0e0500b2251d16e8f6ee330f0d2e5d6dd199dc0119ad8251625ae4793dad85ac8ce17666dd75dc842f6a3049e243318b858121b03401490b86c03eb0b005ac2986c48d1807058616965210c06172619a8c00d1c9825157c551140d8e131fd445b4894428a45ba460cad92c5b456d1aebb0321806233509fd0082b35e47f4194d9c45886b6cecd45490842e218df68a915f0b28d9a670f6c30735058be77038b84c9d12466ee6303a2848b629a8a0c68a896d14514ba11ddea1981c3e120507868b948819ea7b1dc674612b28e0b60d0b85f5861a2d2d761605a8477415d86c0b0dd115c4b0b4eaf8352e5ba0a5f0b65aefaca40b458a413ed6a0dd10575c9b54f70282c5f17c5c170d06c1a0b8e1202faca12a7ac0b6da848f94b3b94b55267a84a38b27154805aa39d8fa2eb2fc981fd54b5526b618c2ed1509df1c249d04a2daa93474597))))
(br 139
(k 8 16 0x1b22af49220d6ce6570bac97cca474d80e472c8d43f2f9643c3e761926a0e038b914aa4182e4d3daa8f8db830b82ebe65050d40a07532243e0dc197c010d81c3e225305d64cba601fc48a552b87e6c0281c640778b68a635419140405269a20e57cd80e47b607fa9a453697cfee206fb68e480b8d36458949314111260d36592f80916f42ce323b24be650b84402c31820f81d920300889aa7948c90dedaec9e0522af44500c7e360107af81f1b650148a275dc7717e5c51c1f654914202451d8149e6a592b)
(k 9 22 0x151c21419353c0e043d6074f0480181fe51c15b8514f4193fa286bfd7ac8e6a092b2848e09038d8a2288e9cc6434070296a05d13696c9b0393da232925f01c9e225e9343515a387c05618524f02a5d87d69b0a2734f02e09d207f814520f0a65c1c1a867059c1ccd58297eb931452e27b981436121466c1e2b470d1c425789c4643fd205361f15a3b45240f3bafbd82308dbe0925290784f291f8eea41601ac9c1352384d35048fcbef6df058281a2505814a9078fc0a0bdfbb0ec057bdd9760505aa911068253ca440934221b2c9f858b65eb680d712b884962404abca4223b05cd8f8125f119640d9dd12594d88f45ed1554553d8957a2f5a2eb23928060393ce64a520b1f8697c0180ffab9c41c073448e3b5d94b7ea4948a92007549a928b53c06928588bf99e4483ed6a23056f5119c44b8afaca4161a3c53c8e9701d3a288a586eb4edd85888df0658abd0bbb27ac928b85ff39a0464959ecbd472302ceea1159cc288581f6d11488a0b2b50852e6460eb9446159481869be4503ece6be5b0528e15868520b22dd8b6295f016a25e81bca89773181aa6df234902cee07dac81fe71cf268b6187c1c816883c8e1f2870eec54af4a22d14552aa19dac5563b24d7be929e52220213f252976f91cbb0b6f6475516816df23844a40485a55c1159491d3c7c368127114ee93c424a2e1593f23b57d49143bb453f22b149ed5e08b6cb4140f8a66c54aaa848c0f81554445dc4864fe7b490165)))

private theorem closed1_9 : ClosedState 0 238 (0x200000000000000004000100000008404000000000000000000000000001, 0x111010100055d5048000000000000000000000000000) :=
(br 108
(k 7 13 0x12e2a7d1188b370aa3c241395412f6350d734ae630a8176300854ab333625db3360f2e8ce0f4db042637059b60a0153c169b1b97f40ff512671388d5576652c6b8f49fd62987fe00878760c9cc9cd784369cc84a6084043b2c864ee7327350fe03271ffb384e373284c241080a242e653fbc99a0f4b69)
(br 162
(k 8 15 0x112df058d4eeb523a5467d89c3647c80d8a97d0c3207956d80fbe260981da4092a8d46d194a832ee3ba4812eb3b85c0e27a4c548e4ca4c6ebe262be2489224d40f32d2d61799f607d84c461509a1b0983f4a63201f62a270708e24210da24530d81c4e54530d884131903a244f5e1f8ae3f89c5492f60b054be492c97b38784486492d6529ab383c552989fa4903d6aa9009f624861f09fa0b21cb9521f1903824bcec972382d2a11faf6372e81cce490f25cce956f82cec0f3579)
(br 138
(br 100
(k 8 15 0x6b3836f20300d0c673c9ac1a5487fa0fa183554572181ff3028487966a3e41e9a971b27204387a47e9aaa7799d245314c4e1b2a8ff40f0d05124aa024191fe0b3377154a21b1733cf2049ad540d2194d246b1b15cfa433c8f42cf30d82c550d87a6c480f04bd83669819cc1fe2e43de6e18b06cb93bc36d72648924ee577b0b07254aa2a81aa433038a8a2177080553260146c074d3ea256c6415033aaf981dac245524bc42e074d19cd6790b01ceee60148f95b19df)
(k 9 18 0x154e62989a86090ff4aa160d81c16a36f869530db182e0705dc812ee2637c864b55891e4264332d0637da3b8797b5bf691c710a898efd0b1c4a73a320d94c960c89c9643db099261309970661534b44ffa09350372625924641b3b84c7fa02f44d206c3216c14689c0cee13042327709b99266a0c912511e95cbab509c9cbbe8661706c2f3a3e85c92e6071aef88f9039bf2892acaa1dc2f92bff1d123fd03ef89c2705cfd0cd10a89e3424492b8190ac1aac926609c4da54dac7085f26924435ece6050144d3997d3ab67096cb25f2a8188cdc038f402f60be7cdc2218a6db21a25ec9955a447a6ed25f02cae152199b18210b0f466f6e12a95cb71e8aa165f917ec03139424257830bfb39bd884aa1a0352af20ba202805b7346441b06a48666fb7b0cf8439945ec0a0b11df803a898c06f6aeee154ae3fb609825fb468f6212b8bf62dbac0e75859cc233767ebc802372f8f40b17e46e3d02c5f91bf7c685f5b2fdbae4daa3dd7f299b72851bc22b864e6398be4030c9ec960d92e0c7ba22b82c3466b705b917d121bf2a68d6d81cf2d21f9997e5fb1874466e1beca20ff83706038684e7ba2069a4bf9d164cddd740b499cc66057095c012f88666c6771b8a9270c9dd428941e88ae770d970f))
(k 9 20 0x244ae4895c560555d23dbee5498c5f98b0d760d2fba381ff8a90d1228a05124e1397da2b20bf23eac855064e1185c33834493554921ffb59e9161ff84d139eaac0183ecc716d66e008d6550d756ed23e4d5ee4e134e6dfb1be5dc0e043e149fbb58fe19008ffc5c1e919643227038abd86e2738cbeaf90f56f3a08c28f38ecbaaf94ec9c88e6d503871b71e873c5b197d5e4c9e370e36a15027710ac9ccc88982e5f0c6af95106a556590e4c6e3180413f7c99ea9913804ddac91218dc268f9b703ff0fe44e9d995d2b15c5610dad4a2b84c97322bb77703ffc98dd467b99278486a15057909ff046aab32f20a06902570a9540c1ea1855341ba988143008ffc333a2ad02861707b0ac9ce94ae135268ffc1350c02d9db1fdac7fa0fef66a3702e15216d192741ffb3cd686178903ff63089170ab5a1a999a03055cd920bc0bc40b959742ae100b6803135e1aa7406434b0b66b11b44844d89559910c0af5d2a2c760ec54963f00cb69d013d0be24edd8da27a18ede2c143e8090c6600c04a1433d37225c6068649d43038a82a034e8093aaaf7de00934fa57018fc2ec5b44c6e10760e170ece60af69d430f68601190c9af6d9250c1b12f21ed20b))))

private theorem closed1_10 : ClosedState 0 238 (0x200000000000000004000000000008404000000000000000000000000001, 0x111011100055d5048000000000000000000000000000) :=
(br 160
(br 158
(k 5 11 0x29124492b2bb58ec2caab107aac6b2f49202924aa2a0295cba533e34cbb3f560f75)
(br 166
(k 4 7 0xa82b3255154771b918575da60b)
(br 174
(k 7 12 0x108c786c2c3ea906c2e0e7bae49d61b441a0e092904b82c30596e111ed6eeb08b582e3c17068741d3e760b67d08e08d6094f8f81ceeac41328223b551fc1a230346c020b86d8a83221946c2e0d770cae6414e8c8021731664990d8e22f960d2658a0d9f0b1ac2a410d8220b1d3505)
(br 108
(k 8 15 0x16a010aa4954060be402e304855f4090b9540615d71f4aa0a9547fb321385402551540c017d11374ee0a812ee0d4f264127a0b8242c13c25020f9337057508a84b02678fc3c2e9e231e23532ae314451e17cb98642be5ac63548c8340c99719fc936a0eee6a9017d050441255628020d04489098f0151201c5150220969c79fed4550a5464987889625399034248c27ed5e28f907f27b5a844a415094924c521f8af86232500455f419aa402f737564f8064489c13051093ec4fbd01e25230f80cb71fd224fbd1e674da649f479282e040b11b4c5c55588dc2d84c060a09a74b6aea14f291cc4496432263b5b2847fd29058a8a10a943269e67126674f1bc7b9c4fd34dd58520b80dad364982a0ac30b00a5954cf82cffe1ffd966bab5d4b)
(br 154
(k 0 0 0x0)
(br 192
(k 7 13 0x281fe931bac5d64b1d84a30cfc6e00e787bad62f639c441284c113d8fa3dac241959d54962599735622a865fc3701d953e7f7d3b02402555883b1e8892212fe04c250eb107ec3435a088c0e77650d611d3098f64c14bcba29)
(br 116
(k 4 10 0x1544b26c32ba7c52008231e26165d)
(br 162
(k 7 12 0x5e045322e5734cba962b6b0aa4b892f85e9d3be885e3217c059a49178361c14d31e84c1942c7a130a834225e0a120042c890c86c3f21126d4891504979d94a4f0487a88824bc9e4b6b3d82ad57584c22090512cee7b3b07)
(br 138
(k 9 20 0x138cc11e7a446c2300bf9a858b5f183e9a4f89c355cc505cfef36b1d73f6235210d49a118d83e4a3a06d5cee517b3dde611dc8ffa1985f20b8693a33462342fd8fe0d210ed8dc8f7eb1ffdedaa0279f9622088345135245722b460e074d41d03fa55cd35e081b260d64492574ed1ae52c2c15068361768994260e3442f970a88d14d5b3d09044ce0b8d52d62155ee0843a5fb03fdeeddb91bf68fd4b2901fe290a416b11e78e11a3cd0928c3fb0427731be85425328347ae37e0ce99115898ca474776e8cffa309496276b570e63997eca6e40feba5223de7698f32958f08665194b4d621206a52e15705bd838075c8254604aa946b7995fc974044cef3128390b59be18ba1f4e2c34fdc98c9f098d8ca131948b44a4198739ce7244c3a3f76b07d38d1b0ca5ce26222446c96190444cd462954267f990c9c496619cd9432905fd9e1bd106815f27337dba5877252660b8541a9368c393a4cbc41a731505ed4292e87e5738f7bec68586b0b0980e3e8d8263f2099644161706e38e2e713e36133d110913d73888dc1606e8aa82e0706adec46b8986c3fe86e6482b135cd634241970c2ce60a68da607094380b049487d2904d88698add6982444111195fd417c835cf6eee0a0682c8f90b82ec5788662a31502428778854167b9a0752a2a0244e19173f90838212c8b924ff6a05cf4fe4905c1c17038dbe8010a9543722054b6ca323196d0e1104bb8aae70d96e09bf3d051fc553f994542e5b0e80d5705d54841d0282a4a597d4b3b)
(k 6 12 0x1d253b9ac0a5239daa07151fadc2b007ce5d1f40415ac890b81c0085664acecce618d4764493ad63b02f338f6e520a82a170382835118082e0d15b1130b))))))))))
(br 116
(br 166
(k 7 13 0x79949a6022841a02fe3c5f41a23054fb1222534fa4230dc2eb5d158534a5a1daa5623f03835fc23560a4b47f06fa89b0106c895254cc82dab3e80a6c8408808b4fc1e975a6029b15cd0227e1eaf4ef9e044ff350c14d2b4cba7b05)
(k 9 21 0x1136e1e9745213784f317f45fb0fed2652796b07ff55bdcbaf62974d3243439e9e60129071c2a53d01a8ff23e40ef21dc0e1a26b246d126335c2d0c93ec2926839fc0243de154040fd38452072aa0536343ff08a6ac8d5886d92d79a11c0ff4cb0c4fd1df0a4c3bb752646b53595cdd068199e21430394b4c1d1d8a5708698c3646158ed4a3f210181c2952a1c21e1430ef4cf52c3d2381fe2915201b76b4681c15a94347f168d9ad1b2649944318ae4e947fd438ffe474b05690869a7f092fe19318840cdb46847431383aa43300b480735a54da8de355bfa08030725846cdf50964679cf069234d0658a2ffde5041457508d282423601417feaea107152c819544b209346d4c7f01814863490c4fba00aa58c437718a0e36fa259fc926909d8a4b6782c9305dd0938a33348df21381d2d12c63a5e0d81cd9870b215e5c9eb7871b4b20d673d2d53e2ccca950e16960492cb3e885487f5054147e0655208ce3a23964fa151b2f1642a1fe81c3f670ebc8466ffb4d4a0b23d7c78ab3e808db833eb250d1e36c0e2901018fc861a46928525d478946c0714a340aab47bf888085268e96008ae96a5292e802288052c0e145ea9607d32e9e8291988cee0256004ec5217fd639aaa0ac050c529481c0200a6807293c8050c5d2b8682b9ada3ba3d292b089fb4cd822088364c3fb1e8141b8f75))
(k 9 19 0x11f974031745a3f90c4e06004b44e3a523226a3c6c7a2186ca30ffc0124af4fea31687486320b4346d3c14bbaac2d1d90c642954a840a02f60548726775d0a43e4d3dcd02d01193b8324379baceeba3b866ac00be8ffb321e21fdc89dca5a6759dc0aba3ff30cf4269ddc619430a4b46dac1503a929929093eb17ec0e7e63326775d291eb485b011d8a42d620f64ccf1e96006cb26b8c7fe1b1221ae3271f50c4f0507522773f00d917311afa0d48df8a91175828094a3da6b1146972902a3c2c4c03f556797f1e46ce355a180a01258110a864159f8b060540ce31b05205033fbca0d4c1a4a60c4cab06d1a43cf054025fe9571bb2708bffe3628bf5f4113d814271e17ec0309c99ec3a02a4a131b009f47d530969ac51dcf14237221bf7e7c20a9fc865320ca61d4ba318a7f9f09a3c14d1803971a019a43a966b050d6a3290292c6be770e1cc84f82a45fc151b02a36134a99c4d8d1d06c2a9762018d2323482d29559e504fad620d88d64a12934823a7287c968d0184b23050f29b62c33582215c51b21234224b024220ac311a36c50092c7127ec94747f55804250d93b641b6b00fd1292c0d254c028a654ce211366436431fc37c28d7dcd2f)))

private theorem closed1 : ClosedState 0 238 (0x200000000000000004000000000008404000000000000000000000000001, 0x100000000055d5048000000000000000000000000000) :=
(br 168
(br 148
closed1_0
closed1_1)
(br 156
(br 152
(k 9 18 0x86768d0ec278414414aa02998331f2b4337014b2191583c123c8cc926f1215c2476151f8e30ff40e89ef0ffc0fe4768615488c79d4a0a38d12216dbcb853c188634a79430493cde2c0286f4ae708c2b1af1a37bd0c630a286764f01750f7a19b9c785aa093d0664f0144d3327bb8426e0715e850c551e6949ea1038a868a1118a8ab3d1995f61cc629704c5817328546ff6b3d052949e691e8788f278162c029562d8a66a1164f4dc0e99430142a1e854247e2b9886898216b5081cae07fa8d6b0e81cae3615ddc0ab995c0f722b8cd8c3ba443bdb8240e8fb3fd8d46c510ca44d23521053145501b8545425080a0703142ca467d1b03e3b88fccd25183a888d09910768484dc048a246b944a19e80555c58a2a92195f847a07ce6d76e0481b5b39874856a7d1fc48b90fa1989d912770395c3b8c57607057099a847a385dc62a10c6e47b2210a254231370d0240a1c4b6431236a840f50a3c77e6049a9727a86029dd421b2e5e28cc6970507e2350a1834c4634e88d427700b1a771b092e40a1f9b8d70bfc14568f23c5e6e07310db2b3209133c8582a0975)
(br 108
(k 8 17 0x3f97d3f22907c6605f9199fec253c7634e8c44332789e3317f81adb0b971dca4940347f26b54902235ae59fedb65a4b844527935c50bc83e0d090196b7c036bbad6a79254f00ac17389424239a6a0de06bfc8a3c3f6a3b88c2e55032c864590fbe83e0311b4dae1aad552236f2d1543e17069f89840a685f342fd0288d0d0d9bceb37a783e02869422344832429a5a0d83c4a553f350251132d3e8c24014b44b966ed23f8b40a69311bd761a825566f5d96cd8fe2b9cd421a284be7f4f17c5c3fe5096464c69b15)
(br 164
(k 8 13 0x5aa54888fab0882e8fd23d422d37094d83c408af3e01ccc242b374327cd62a9b2907c070b83e0a86152543417069b4ac0708a2467d93a171180b2fb607438f4d8580d3898c2cd65480e090d5740a6c94558147c760f8c30d8f83d0ca9ab14894dc00d0c1fb130a83b48fe19729ae136b016fe2125da20bdb4fc84208cb8937e23d32216b1da250c050ea5c2d5a8fcb2bf432243a426e3e0291a16a1478843419e9a5cd251478751a0da92f)
(br 162
(k 8 15 0x86260e3707a0a0287a5e8b091960fd97a2cde0f11172972f3b01f110a8262c7a0eae01cf45e029bedd561781f02d181adf1789d59bc2401cbcde123b0bc0e6ea52785a1e22a2068dc0e0340e1b8444c25b66f8b0869709158dcf43d0fa136c0edf01cbc01bf88c6361a8d3adf6e0bf44266307c7a2f0283fd2e120f8262fcf01c85924ea5cc6c3098b88859be08a5c5c1a6f0441a434f0de18cf5162299294de8603422352f77024df2eae024092f5b8a97c1a6f51051621083fd2e47db78211690c2e976f028be644e9162da304b0c26de2f110b17f846431f89427495b76e090883f621958466503812112d43f60d253fd8591f2df79)
(br 158
(k 7 12 0x901e7a09ab6693c432044532b1758ec1f8d0adac143d14864148650cca2a0e05b6e117398a2ff1a8589d6b148d61235225728b1487fe059a4429aa92d0502ed20885a55a93545a7822290d2118b4b8d4529543076f)
closed1_2)))))
(br 164
closed1_3
(br 148
(br 166
(k 7 14 0xb8bb6f84974945a125342e06cd532df031062696894d5be17210928366e5849175c250ad42021685602e3f5499d4931de6800949d4fe550f8ff4860f10c02220a1095c529b1a87e190e83cae5e83c8d3408a8aa45b1183ceef607ec9ac3284329e522da7574041c2909f6831487577088ba79960a070969)
(br 108
closed1_4
(br 150
closed1_5
(br 90
closed1_6
(br 162
closed1_7
closed1_8)))))
(br 152
closed1_9
closed1_10)))))

private theorem closed2_0 : ClosedState 0 238 (0x200000000000000001010000000008404000000000000000000000000001, 0x140004000055d5048000000000000000000000000000) :=
(br 162
(k 9 22 0x5d8a2251f8b6bd128fd5fa1312f045fb47d87e0e2dc07e6fc46632da75844424a8964b69e09fa7485dbd3d741117f4b6a3099b82684dd2a104fd034e9cc9aba3f39c11b9382153ac2221196d3d4411a7ae8dc08e09f8264eaa2ec5c016f098920d46831b6835442e0205c44b6aac2139b8581aab348dcfa4a1e13a3f132b465b41a2f8da4607888b801392598c3ab521542592d9f89603b912ce642692708c42275503ac605cab3a27231cc58cc88c5c23817d25163261107d5ba8896135d426e072780789888bf1c8dfa9e3f5b15fe0f4396cb9375904c220f73751502aea0b38805944044a0671cf7a8ea0760b5d733251a4c4f5c845279e0b7ab78d766ac416ce2da5f0b935bcca5893510387727751eb48ea6915a649605a7e4c7aba0a3061c0e05834220709854146e5e04db41a348eb6a6f1f8baac2c84d84160558a886e2d898d27500828a815512c93c379fbb8dc263781416029e8ead2b6aa3e8d27e0194c02c5b55892813615182c8d035a2a2630342ca606844f414bc2428814130e17022396104756a5348530e9a4923fd2b55544ad5c9bcd2063343c516b4f9253452a8aad3ee607ec261c1343cb222b908c22630ffd720d391b8253f76022d8b903b08ad4442878146ed23d3a8a90e730183f9a37349381ff82406c403e5ac09550c80f9158b617625e4b3b)
(br 108
(k 9 21 0x2cc01b4acc94a35c8aa0a370f1a4de0f2d48234818bb8c9a34e4b587764ea824079c9384fd251760200d9b2444760b1eb08cf26d487c0199ca69e0b1db9c0416c3933a90199d3c24c4fd790489e01f7e7050240a12e4a680ff3b1bd982133d988caa950aa494f058140403254b09e592a8dcc21223258bece73f9f05b079542ec5e503e4a606185bd62c5b528ce4ab1182e1f856292c1f258242eaa1e9de1927cd3027f0ffc0caa0a4e00924fe569cc6e465698c463784819282e1f5a8e58a3a2a42e0f1150ab4b6089b8a9c5031c9f81bbb8c9ccb23f00be8983b0113c76378700b08c28dc5c37089cc745b62804064bfb335a73051304326671465fd24c16aa26962a638421ff83da59203ce4d211048dc3fb791a41e616b0243764d88061e07792953c80d9cf85f7c21c8726f59ad98c220ffd8f263706107e53cc6279cb875556691fd8deb332417260fc83c141bfd76e173808932a809346ebb55816ccb102cb2952ac999c0a973eba0281f81488060a4e55b5d0ecb0ffd32c7250465440b144ab3268040c4c09c4a061ffb2c142fb07b48220126a4c4d00b491fa6703a1ea9b35501fe28645cc501990bec542645c9a4a017d8d)
(br 158
(k 6 13 0x13e5b5584cf404098ac224f2e9c895661e4b3481e1ffa7c560b04ffcfd982c56c208c060b1ccfa952cec15a2a7a5f133bd2c4cacc4c44a50393cba0f6905)
(br 142
(k 7 16 0x2e93e0e2b1c93e1f8bc9a9fc1092aa7d158e6420aa7d4d10807bc573f6205f73e39bb1c38f9a1642fb3db3529d98e0be4d722b6bb78ed769f0ec5e07c934ba17db5847d85f6265d52aec779a356672c2c15c98cc27d27de2a334cdb8c17384fbd26d53d27d822b5d013b7c705e9ad70080f2c9f17ec1fb2e4cbc2f2daea97bc2c93126f12ecc926056dcba4a77ef2f6905)
(br 106
(k 7 14 0x93c85928e51a0681aad090a80aab0aa68aa0f901a0a06849f47d1b0a92862b6a08de9a28c145c8c379e42fb051d162629af1c2ff094682a05f2663f48849d81a1f23e42ff468becce7a5e02a7f2a90473854ccbc1425626f02f99050b1c83c4c05c5e1ffa34f4ec724f37b2c3d1307807dba88ad1996299b709699eb9cba4f0240667b5c079613930569)
(br 178
(k 8 15 0x7d178dcc7095d89a175682e0ba0ad474b71e8940679049bd983315a02067a04a1ccd609e979d80319894fa17d8544c075336eb3c70496a7d198544d3e3e8541a2fb2f050780e0ba042a2fb1344a1397f40e8104ebe7fd4f83c141041e0a17d8a99d5417d8fd4613196cd0bec1346b9498297858031980080c470556bb0f02d981d7417d83c3c854ec0188b84ba1e371772ce2aa178a33887a2fef992a8544d96098ffcba0f0569)
(br 98
(k 7 12 0x154559f4cac41e8e53e113080b8d8a79b309425b302c3c010885f6251982898036d01c7a0321128c25d1bb04a31c974dfa1e0095425c12e8f4140782974c23d388e6c401aa9c44a391369)
(br 90
(k 6 15 0x10aec0d0b912bb378224202254f0d211129bc3c1cb3039b860aaecc3e7c072f498f40f0b17c0759a4c7fe0d382ded60b0784fd1e9c4929306bdd825e9f05)
(br 150
(k 7 12 0x94a6110949b08121983aad22155833233fe4c0e7a0b18555156440784ec518855607091da2a20908667940929d8ed1dc3b797805cf43e675581d54244c1bc0791198d7553f8a8fd84446e07291198dc45544c3c511d926371d8484d04844f41e8dc25ab8e2fb0dfdc1c4c63339456de8d262b4545e7a046adae2ae664c6e12264f05)
(k 9 18 0xf4f131d89e2fe81e1ff8330ffc1d66769313c7659bc8764fbb096101fc237b70dc9e1cc9a1d93de52a1eb36118e776e2a53ec67cd309f0766d187fe54ab4229e1e0084899c81de0bd4df8ecb0fec3b021090bea89fb7e9d0705f64f9d23331ea84d189fd39315617d848a9550bed66073be109fd57a8395fb721469f5565b34261232f353f66799d9b83e1903f6f713f5a637efd68cd37aa7e4c01152cc7615389bc2fb06ca308cf85f7a7a237802421505f6e21a24de4260d78217d802262b6ea20df609137b8549f08e893e7d0886f48210a824074445f6b39f0982b0f46663c8669977dbdc829784f016b8ed52370fb8d3e27066812d848446e2ca84461100426cc4c32d8f2a1983f3aa11964130e808b23e17b30907cfe07068049f438e93e1db5074a2fa0d6c137eaa8372a2a0388217d81dfc3a208685c84ec0444ce14ffa7ecc0e6e5e0043a250b8341112835673e5a8841a7d134b3910cca8becbc56af859c8afd6d5a22a92fc6b8bed0e2a66260a00233e127985ab3f767a07776076f5882f939ae42fb658dcde0392adf465e9f13faa1b6c59a253b3d007aa6f23ec1f960a7c3c39093620f37b08dc2484614810e40eaa2980878c18717b7d183e0718f324f93f4222fd53d130a349b782337a6a1c0f2a9f05437ddcbc85c714199a6f330bec34bc288a97c43824547a6f0557c6fef21c3cfa9fc713050b))))))))))

private theorem closed2_1 : ClosedState 0 238 (0x200000000000000001400000000008404000000000000000000000000001, 0x140100100055d5048000000000000000000000000000) :=
(br 156
(k 7 14 0x1683aa353642552d0b81914d9108fc1f80d1aaa21914d8a806452b0545a3a65836e31bd28afb55cd8351a4a0f8f46e050ec6e75084f23e12177b23e177d1194a8d5d9e402a978d1b525a45b3)
(br 140
(br 131
(k 6 13 0x69008b81f538dc510b9e974c2d2d12cb8859372992637278ea53051db48172094ed41d999d4c271213d090f2d25930d48822700b4451497d)
(k 9 23 0x678d46c0621648351b06f24825a06e094f6d105921ba7af8094f49384091c8a58b049ba78128554ab48b54a7d186149b4ebc9e3084a888b30b4ebc874f06ef521a70ec9e12661aa05061da16910fd1698f3c5fad4886e30a4c6e220229f4e93ad0dfa760e8d21d17d5bb2c95b0640e945b1dcf909c2535a9fd1a9f098661990842aa9e121b98c4268965b48909a9525f4f40416da5a27509549dc8d34d08279cb49f47d1d0e4aa068d1ba4f199e92ee13909142593d3cd39c2a564884faaf3b011f106752486d55421a469af1e8848222596493906c93485b093b938ff180ffd697cb20453dce5fd1554e3b616985501ecb1ce55e008f4eab9c5fd07e4f582391b945169e608e42f91d8234ec20e764c3a75204a3472751f17cdb5380cfdd8f2c70ec1e370dd3da4370253c7a22cdc763da5d906e131a3481203a555f9bfc7a6edb6963952590deca78973d8d27450e459c10e5d4113d53c6fda70fe2c80b8c594fbaa79164c08592e393438112707fcc6034e7a084d2c9276719f259206ec926906c03c52d04403ed65429ebb2949e4210bd4f404d11988c5927453700c7553925f4b23eba08a951a9f12e9e130247cc55d96915d42898c27a8846455b26419b8021122809d38091424f4e322bab488d010f9254e006325548c9ba8cc168064da57414a729c767a118ad04c390f02e52107fc634281431c39e81eba2201a24126ed20ed855a0ed452e771b8489e0508421893d275744634105021d4a90b5c4412661d9c8723d314857c3942806091c9b83fe7d5917))
(br 154
(k 8 15 0x3c574ed322ec9963501a442f95251b50ba6f91447b5a2303012b4564a0a27970ae80854d43c5315833a749c58dc25a4356488b0fea14572e72129c28f09038b41b048941e85158e701548540e1fd718b4f4910246e970164855e115844799764c59c9d9460065d922d519d803648789a9c2c1115a7ad28f1c80f925cf5521f23c743904a283e79229a938451aa1cf4728f068a9061544cf5561d2d75)
(br 100
(k 8 18 0x1048a03484d65f011fd7a2a0380b63108081b553f07844a515b84dc0c0848fb0143e683c3b80b4c1f1e09fac2934515cb81a4782ac3e683e94560619cb81a034bdd9681fa500915c270a9401210d81a5c5601a0222750ac79a80b2f8bea56101158b724014bb9c327701c1a1f73915541fbf478ac2445a7f41111b843fa63468dc438e51e021d7198c798d15ac4b401156b4568f3f8a8aa3903ba4b1ab484fe022158c0a2b910f81dd3fa0515b18dd457aa701d2655028ae44b40c108761d1e0898c6e77e121c08c8f08ad1e2a1260b9d1e244ee0e1dc2455038d47b08e44508c3a0355114e4308ce351e022a23ce47a296ac0200a3c3ec68d1581969a83d15118cc612fc2b01b18ccf40a124a7569)
(br 108
(k 9 22 0xdd21ea43e209141235018683e9d5f1528f0349116612cab53c7e208fd2f7e2dc99265f93e741add85108d4540330a048a5d1163c2cab5141a2a62865524e415503e9e01d18bfe940906ecb4ad23ce4a60300d6c7f2fa3ed4b508ac38e8f11e41a922d5a34318b86d1eab0300f1102d487d249c452851239229139e3f0b99e450bc2872450bd686e27598f1fc9904a280c2e895505c43c296f3c746a2a09f2796351b89e376b07e998a1cb949c3908a1c54270a9a872032ac9c3d156b09c72050f054360355b947211f195615350548b6b33b25e839ad50817147d1f2d03f87f40fb5681824146d0245c3e237708ccc77198dd26b24a2638c4510c0a0c07520d8f8b645338461d2a5140b3a07f8c8a6a03271e4b47080c9c5a790431a6a6babec41e1a1a814431e0182109214be77030d938b81917409645d02bc95b524ad21af4c3e03d2f52330f9685c2a453145a2506cbed9698145c391f13c9)
(k 9 19 0x2a528dc040e1e11e9e2cf48cc3f552645089e833073e8542dea8780e930500f462fe8883349b0d385811004ffa811587cf4018f0f4940f81cc2014780e1f47aa9eb584a1105091e4cb6a8cc6e5d4585d0a8cd1e13ad50b5839aa6aaea2d5a231742be61c074aad211c2ba2b3842eb563c3aa22b0323ca154aead96837010db54b215c58a94e0700c5716157900fc80c9202155f90874510747916e15381c35a9e3c3a072d5d11053d58085d1f4a35959c26e79250f0461501139ad8410954045b12bdc7c272c8047747854b6c3423709401038fc4a7a661996c19c9f0e662b3d1b8ce70c98dc8f2b8bb1091ae16a457e13cd0700c260917f27628a0f0914698c4e069d0735515ac0b4441c8a09331a25158a4c221f927b4cd66e04e65aa15b4e1f90907844f403f30e0312ea82745008964d7415a4996d8acce0ffad709aed92ce2c84d52c9111448af50b80411244851e039153ac77e2795aec5821d9d131e2b2ec5cb8d909a7c9e0b0b44e358f11a322dea7ac28038b7aa953eaf211a82e456381c5103a4902214b8d4349c7a9b52e42352d2146a2a2be139))))))

private theorem closed2_2 : ClosedState 0 238 (0x200000000000000001040000000008404010000000000000000000000001, 0x144100000055d5048000000000000000000000000000) :=
(br 108
(k 7 15 0x235ceab0a6c7f5da39140d3518445214986342d49f8063f00d1ae49c1191c6a022722aa976451a905462a0546493590d8b88a0b3041fb08eec8a02de4d8c42de6aa41fb4ce4a5885012585c8e3d0f44e6aa769)
(br 96
(k 8 17 0x42af61cd5181a4ba6655b7761b41a7ff3511f24518ad1d9a3e18d0ac20e32624fe4b968a2271f3101dd2612c8496b0c89c8536d1a6c3e028a038da2701d2462fe1b07c021aa33f0443ea3192956d01170ce93492ca6cda31a4f741a318b8633bb0834b60e3d089788a289888201868069708d5572190bf95b4d729eed469245010040e55170a22b030085c8a551f6f08e022b00cfe631687e034098c5e921b3108e93394d8360d4d98c066201354b)
(k 9 23 0xacb8190b6fc9ea452a38dc320f4b86e47c9b41f520205f9195683dc80f071b41b5206c9cc62c5f9388e0d015cd185f439725f1b868081c0aab4045aa61bdd06ca9038546456dd0dd2f0a2e309ac6eb9088551fc1f5ec2a503c35366d0fe94a39a143c1c932a86b610798c6e022fd854a2fba034fe0fda6c3fadd3515a880ff088c418fab665c06a39a8da410117c2bc9009388aa515aa8f8102b615e50f5d80d6d19030e8d1308ca282756a14a61e9a1586422ee228ac1e15590485f90e83a8937d82a5942845521d07d6afc274d5508aa90f819346c630796c2207ee801936dc3d72110703c0f5cee8445c566991f6c15c8448e3e2e51b6ed309c2eb9079897e8e0aa214c4e9b030d85c5b0a8e83603158481c0f01824328a2d816e1c6f6e1e4503088249b158253544f4172286c6d1f03c36c61897cdab6110ac365a0d844623b2e5e158562e390248a01bf8e40a28c6ed6c11e8140931b09680f1ccd9043707bf8720f6486808d31b8f4e61e81ce6c2d6c12700436610b47a0f3f8ee23319fc048b5ac90f49c0a6a648c44e451c95a8b4897054463f956b8a23614552061f593100815984a2774718856b222cb7d32e739209c5a6216d1d2e72018fd9228d5e72314702a88d23e6a30a9cf52c1dc0c9a02bd07fd0a1080d7a3116f28be085b41a1694c0a064d8722aa8ac1703fe5f0125ac80d10809548a10815522b2a818c85d81968d807f5841d82f50ba8c010b4029a00818c444e61466320c3808242e4518f692c561788d26090551028c391473da5e691f6f)))

private theorem closed2_3 : ClosedState 0 238 (0x200000000000000001040010000008404000000000000000000000000001, 0x144104000055d5048010000000000000000000000000) :=
(br 150
(k 7 13 0x338049aaa191aaa20092d84590bba81f2c1931129822305072b5046a78715aa2a1636d17c22239d010a2225354802469a0154446a1310635a73250f007e5b53b82023105c62ba250c2a2120717447e93d26095105ed08c1e392b)
(br 106
(k 7 15 0x5087c9606312c942972392ea711c624a07fcb48ac61684f4ec384c8a311f8188ca13907d8788b6098c5eb75d08abb2f310513c5a1f2894e0a1211d6e3e05068ce0d178482e0bf2068f76288bc4c4b096da6bc49fc94c472451140a0d230b)
(br 104
(k 8 16 0x934508a9e7411288341424d453ac2748451c0a0e02a9c59511f0e6615b57ad45b015443e678142c0c278980c42462497d4cdd388c432032fa69684d6d2c86c311687c2c3bab48a0510aa8c5441a7e27e4550269d61510f864b41f6275652e1f098311b0c96d09d4204827f1794c4d9c72555a8aae500fd1372915acfe33b15e2b51caf88eb522b18c645196d2e5ea0b42cea8916c7219732cc099e39029780333b581545245b0df631b9a9c493fe8e42c5f970894516a4a1cda249cbb8ea2d2d8c90887d82dba5f471f86809e2511782c3f9146d446014ee17749cdd5eab721c022f6685b580173569dc47511440a7549631c5a21f0fd64c5511b035460718877011f9cdd43e3b978ee732ec043e170b2125)
(br 152
(k 5 11 0x1765c3213002c22f0b07c4b91c165e7f2d405b447058fe557320da42068931)
(br 112
(k 7 13 0x1cc320f0fc1eba0b02c9410aea5c9e20dd85e3916954f141cb0292e19174164a63a25f84a62ab6583c129572e5c2303c716d2b4a2625a256124cda5e8e082ba97cb0067126a887c32409298a48551288d421e118943fd8940c823f970fc4a050785868260300c360b2f154061b069f85c0f3f8bc847891cbd2e0b07a08143f179c85b7606817e484fea273f33111)
(br 92
(k 7 14 0x3f91fc38c5d5ea2bc2cf51f83cbc05c3aa85e130c45e4b0b4715e16be7517c8e49015b2a43e510980b8be2cc526168bc939e16e2094061f2f0080f2f1265e012485e88064b0bba97d8c970c5d4754b858d69715526317508fd474ba4c2f3dea460db2cab474988b0cff2101c17511)
(k 9 22 0x10e935397c06390110e4f5513c0207ec5f52719703196d1c9239614f2f8c4010d09e63474b8b8b7470850fda393ce6a43d443a80fb393896d6e3acbd6bb813426c225514f5381310572a909cb80ba8bdcc4b896bb470797c0f03012e494472f38ac8020fd80fdc38c425131fbabb45e3e21e5d6e13d1c2e2f2ca9c2d2d805846d26ab46d5b3bdb87896035c85c72eb420fc025f0b58d0ac2319657e009340697189cbd62c2f8c4aa73d2a707c2e0784c14e1fd211ce0ba42f2e5f0180ba81e970ad25ea4b316029e8e2f11004be7d108c47e009049e030b9f4011f908c44403208c45e5f984a9278c62cea7200907058c4a2a4b4212db74be0198e7404a93112b041f617c0c2d07fd344a2045487908183f94d8702e71251798837eec8c49e014105a6220af836210fe48231c501e63122040c8231128bd2401b149b9a0092406711530e1f1c90ec84f99518b6e5b587a9bf69d821b53aa70112a7f6952dd538c475216a40353ce83ec25e08eb529d5b22dab2671975d19e06415a8c6b92a86349e78188db433aed6a13cf5788d246d24a248476b89f4030945e00e654674c52c08c3fedd0180868625908c9496550089a010940223972a92f745cbb004325a4b128c6112a92ce22e1891d72a20061c250087f6b951131f274215bc284b2d178056cd14589fa0be44b134753b880b47e250fda9f44b275316084e4c1b40642a2134e8512d2a8f801511711a30b)))))))

private theorem closed2_4 : ClosedState 0 238 (0x200000000000000001040000000008404000000000000000000000000001, 0x144104500055d5048010000000000000000000000000) :=
(br 152
(k 8 18 0x230550223db388240220abc923115416af1aba83ce4550c89c13cbabdd473311fd2aaf150c42aaf0f254be3f2f2116e3f92ecc4311512e4f079c8c59527054bc640aaa45e720f048c6b407a4a646204cc76c1c6c31498146aab0c473b6188be54955581b312a80533b6eb121640e5d0c6230b04a5cbac2629b51c00a381eb4e41fc362f6127a49644e09d3c16be308aa5c05b5f047a071b84e643c0546d56272f050c589108655ed72706c0a2a40a242b2a62d6254d65f1fcaacb51252a17c461e370491dacafb1264ce4045f11978be17f824ea0a3a89faa306b7acc83c14bc554c3129889270f8d)
(br 108
(br 142
(k 8 15 0x17fcdb3e224fe051302a0ffcf82f273409e5d5939c9b6c40b5db202179a37092592a8e62b92055b5129a2c925b2551385d75ac649bfc0637973936d4e370148fd1833aa9518149e64acc989802b15b55e0fd54807e8a88f2472d616c044a173216c64465500327cac9cc543fe48dad60db16728d92272e80fca169d2e3f938da54c483495cd5a0a84c6e972dac822f5c4cdc8e6b28e4c14250b31)
(k 9 19 0x1931d88c53e15930786d0c925fc5d019fc03170f8063f92f836924e08a5c03649fd3c022a31aa44e108d45f23f8321b13a1e54da0fd042023f139359e1b89d905c5f24893020201844554dac0cc9952925f02e233980406770cb593819110491ce62a0ba8e0b47e8dfec10faf17c03068beb9678858764922d964540680d4117ca27647e152717c2086926bceff27d722110eb50b54846bc9e059c0c85dd249010c1a15784a157e5f089cc1d0089d6454dc1f19ee50be680802008a976314920815cd3f6ccb8be0180fb749740437020ea74022b3e2fc2e7e2312404031f804622ad7b61ac4202276d80e83fe3223138056cbe2d9b86e8513ac8a87d542508c3fa1181e220c829cc540dfbca0615d90044f025496d5a18854151b1fe9260b53029f806cf0e412a61b5f1b80946c4e2a299fcfa920d89c8c139a1fc36c567f84b9e6312408096fd81f2271f8946e1cc55020a5500bf843e40f9502cf5f18b32816d04b5255008152c939fc0225191fc378acf8908cfe050e4fa026d1b5d24a55536b0033943939fd56151fc72031107e17a90f8142a0188c94c43f3f83655128042b12d61c756350abf8fc3b320ae781b40955fc720e42a59273f894272dab4aa7f129bf59f120119db13))
(br 104
(k 8 19 0x5a173f85436250047fb0da844a1f6b0b61b51058292e0a8280cce0287f2112f85c2c3e0542f4f420ea54225ba5fc81c6ea20a2a05a4964be360ffe03fc226fd5181d2b163fe8353f6b14422710f82c154c0b5768207cbf86c6703210978b008f42e0714416c434bc4b985ac0e72044168b0b8d8142a18545020d81c422a72288262b1f0b9782e0b9cb24ce1a22e5c16068aca98856db982d67fd058c23505dd8bf208d89d03a88a8441a0a0bb942505d04ce3f0d318d)
(br 96
(k 8 20 0x38b4d843e4ed7824b18092e930089b023ece00a74011937344265a834dac20e0c6c297395783f6788404070d01c920d2f671b8720fc23cf0167131755ec925c494eb7404c90d670b80e008dd9d4626221e05c4a0e0d126723e67274416babc9ff7ba641c23370f820c7ed44b6a13a5af5e5b2a6221c4baa0981f85d856faa0e1f0e2636168addee04327023e5a3fa24bc2d17ce9ced8670f8d074eda5d93aaf725604c51610b2524493dcc42229df96864e883e2d546d0befecf018daa3210f0107ed331159544e016c8f8623f2f87c07b6808b80e1b00cfa071e892075b0d85c461e111897b582e491032ad765818fc6a1a978a28117968dc6d93fe97810b96d6ef75c83a589325b241c1a5f0991c1425862a5169ac5e06c65ba7)
(br 92
(k 6 13 0x2a476a8955123a641fb18a354e5d00c364ba2c7a2ad656ad978ad2898a2c254715a51032385572b70981ea709c38261d112f07)
(br 164
(k 8 22 0x28ba51c2e06d45d2088fe675783d12f54ba8a854e4e0e1509c3f86c82d1515085c3e2b1c55a1f2d0ab580e0f0e97bfa83c1c8e596b971840e154583e9449abc1c17768ffa1f49a380f0723968880e471fdac0fed1c4ac98455e0e01f127f6b0d8b81f3a4eba015bf935c8c2e7ea5b08a94173ee73f59752eaed8a92d0a81ca5b92a43e15038b6dc08a85469d0f939ba2a11a8c5974dce44a249446a15a8c545a2c5af164acb8b4dc73288dd4a2d0e67123ae9284a363889c4a260e96258b96b5d81372885ad77164b376a95e3996ca2377f08c5c420d0f2f)
(k 9 19 0x824b8a8bc020da5abc262c8b2e92e92d84c90e9046fd27cb85dc90e87d4a4f2b14c4d9c3d6a811e9130054200938516350b8caa27532848553139e80921127cd4a880542fe0c8492fb1809544e43804554ce48528ba47a9709c2603a92f182e92d5d2a18b2ea799352369240c5ebd2109c3ac91f9164707482aff2cb9545422f0d670f0232e14bdac2d15795ebb11034924e568454aaa508ac587aab0c2114724b38989433a87441a1bfc030689ca12167472f4682f0e87ce510daaad24168bd9db40792d2672715386803d862ce4672f1503cb6a53240f1523b683e920bf22f0f4ba9c3917bba943656c4151b42a063f4588b4b879c86a07c69780f676a945168e1e9b44c57a5596728d2388cc8381317d38cf67164562c9e8be1706d7a641fb1a25f23db9c79e0d3f8859ca92c88f42b61ec6978443c5cb3cfe21670ad2d2a04cda4d10b38a525ce937741a8e0d83fc2113a54972e726e0fe4514936854530d8fd646d2484c1c5d1784e9c64ca8b40a9582eab128d05456ab2f817ca2402c2474b9c8bc492f85c7e01125a2232f97ae85113e4555742fe125442aa10544c4a2f09a263517896fc1f974e55499c91b004011fb685a3f91f4820110592a203491fc3617008a82e012f210e4131ce1456c200af892ab232c8aa398b46ae3391125c222aa61e17ec0e0be151edbaad1a1e5e932bc2e2e99d5fba212a4a1398088c0e5fb39376b)))))))

private theorem closed2_5 : ClosedState 0 238 (0x200000000000000001000400000008404000000000000000000000000001, 0x144500000055d5048000000000000000000000000000) :=
(br 148
(k 9 16 0x79319d80f2dcb858e4970b8cc1a126902c1318cb85dd40b18ae83cc44620d350b3484c089e6f793351ccd21117e43d74058c484012eb1a4e5c031ff4516349744d8b010045a0905e013563190d20d0126bb857c8240602e35524e5c268e0e3485f63525cbab913f5523375001195d1da2c2617d83817db9e9c0fc97f5a62bf065c2d79318f2223fbab0d52e0d424e63b084be60a3ad85fd09918095607a2c3b33972381de21f2f2e48e073c8592fe38340e02160f80e0206aa43eaa2998c5b1f876bccd7514390bc010ffe5554b48bc3fbb70ac2b0c84cb4029a5696456068e3b964563b0bee9c2b11fa5eb969848cb0116a1c7707fdb2871ddc60ea72f1d2a723a7f62c1d15455b71787fc017187764e417d83c030eeca1c26c62204d7266550bb448a010d30ea7fc5e02b208d726619b44b48a621a8912d4d2a9140d010bc5d1c350700291078ec9fb0ff8021d01908d62e638b45e0e2217460d28e29da4ee8da6074b8240f0074407332c8011a849c51c2c1dd1c16d1075d25)
(br 156
(k 8 16 0x78fc4b250faa42341c7e0f2f068183d179283cd2259faa43e0307c8152505d8a0bb941fa1f0302dab6285c0c661e81c7f1fc5ccc95536a129e4ea03098d23480e457a0e01d487c1f20cc4762075ab2c260b4b0cd3e449781f934d4e9f0abaa2cd30b468997a752a4f40e448f83e41f0b81c0e5d542f348c412a5cf43c510f87a1e2dc5e152505536c40952cbc0e6276258063125978598941884fa4a0549406aa1605c7e730fa044c6269758512c065503c7f269f614aa5e18e9fb717fdc2a53b1fc3e4d0183c2a43e76093d556901cbc4b189fc2c944b8c41c693b3a8073d0182ceaaa5a1e8125e4b10b6ea53b3a9f87f25859d4a94682c9605838442aaa266a055346a03119460265a9a312ad58481f0b95f6264b188589a3f0f2b)
(br 108
(k 9 19 0x3d0f8cfa4fe0fe8996432398727e7f271127f11a5823438bee8fc135e80c0454190afb0fec0c9bed124f90f898083e0c06e7a1f977391c4c6319199251407a57f97f3c4e0c2e7f01826191980ce627d1a265d8310673135f326248a03020042b9258a281545649cc060180a59082a3d05a4c2269a64258dd17a6d953d8cb84f93f824898e4b47e1fd01ffab2f92c1a3f830b8960115c9324176992c3d1bed12a797131cda801810fa1c1f23f85c1f0be68e47e120f85a838d27cdc960613a0d120b0e3ab5b048997497394555042272e809142a96a253e69a4c23f4040fbfa2555262d3d0fe81f942f48548a266a0d40426154684ffaa89c9a2d4f84e3e7a3a048aa4d0ed886f0e06404593f2687704b1064921b049ed383701698780085c555ad4e38c43e0087c5b0e065892d35ac0115a4fe8089c5680b8c1a1fd2c522afb813569)
(br 150
(k 9 20 0xb72168c0021585191886c0ba386c77db4e0e008ad250184aa901daaa807371d97614010a8ad250184a011d80ed5542501f2250d10208d455a4bc2d307e4595d01850042a9a7a1e00aa45d550d85a1931022aa2a9750aa579d3b4c0e1ad2c845551c4fd52bd6de8cf30aa856be10049a3f2a8957406aad29e8782d8a8b4f20e03b041ee108a89c2791f12c0e2d2a804cc01aaa1407f553c2a50f499e9d9a82a87ff48a3844d4040101d343ce403a8437ca8caa0a98c1c771a1e2a86c17548455e1f4e0399cc40107c66765d1786ca526bc492539782f289eae8780d269d9c8c4d4741b91d2c26d4878e4ac0685c3c231c9546a9657d87318878e4391df61e3b5e53975b207e554632fc283b5492d79e9a7576206ba7c2475381c250b9343b4631e8c0e3547c8acc103f34e3b0661f1d49d180d1f8bcd4014dab003175f620745716073109)
(br 164
(k 7 13 0x254291435108941b24a28ac4e054ac4cdbc6abc0a91c06c9b7353b168586e1d0cc4922bc4ba3a0b908ac3c970842a594b0781e8a5112c8a1605f22fc9cd4e0b23b1959d83a930745c8b2b2284978120f1a8940e2d13)
(br 188
(k 8 19 0xad46158755e553705f9595691c76a31c82a0123a8cba39af0f558511c9750617129f8b45e4d0360f2f16894742f4b83c721c8fe5f22108746be22a0947e1283f24849a1c86474c917aa8ba6a1a03f28b5d0255da74f8ecbeac1c069acdc5e0705915abe5926a1b6c81b54865263397398acbced145787914552f8746a12874aa3b070f41a1e6090e970e9c62c775e03a4e8f1c67470355fde3d38aae52691c565ca5d46470f390b05c9a451d8ac338ed2e1f0d8ae2d7c1d408d456b2458ec1c212443e2555728ac342b2687e8a35ab01f923b85543ad54b81ce4241187552070087802070791ce478a9c7a57d8a964be164513)
(br 196
(k 8 16 0x15a5ce612cfc466a03e4030e01f2aa2b42e485ff1a8519a9242d2ead0d82a492ab24e5fcad5f06c1b2a97c1827058e45f0a192b450fcfe0ecf43d54a2c292e468085c84970a95a640b3506a2b3fa29342ea93934c8a261782732179a90add7091c76392ba30f0ac568ec2e5e2b549ed38024d648ac794b8ae2c550f85f225198ac2b0f9e802331e8ad142b872f24c560596466172a81fa32b2fa709)
(k 9 20 0x14a7a1ab1c0d6b51ce72246855f4bc261bae5c297099e6331fcaba23bab4342a0842201e13262ce4260e5096455a5538dc590be43f26891c47ad2e802cf238546e7097c6e3523e6ac979e80e3d5ca9c0fe1d0723f47aa2569994eb7592f1ca38b20e954b22ca342b325e6e03804aa3511a3054c6390983197896a41a7a561e16c664281ffc22b3d1cc3d079440c4295466730f6683e4e92d87ca23a0a99b0a934d0701e2b1d10a1e15f73f469a23ed0e0f9739073269c8973532031ea5825954be494be6a65162b079ce4866d153842153eeaf915f2968e730bf2134543e2711c4e6301a31103a4d3ff8ac5552a580f00554eee3a311f52bc5fbc94b9c9a9d80cd6c67d5c74698c1087454c6134be1f95b4b9bf4f313f4d4f417c66b6d53d4be98c9b94b91ce400abcf40e2601d54a6b701c99370691c8c3911a30016ca7f1d5f462f1e92c0ec10c947cc98f40844e021fa325b24e4d4ec8d0962d0ee384c15cb52ccd38596a0700934608acf61c554390e6fdcd00e97f54591f22b3964848330a88cbc724b82b57f8655a6a304578e72a5099bfc5d4b84d460e1749a0300c6c8957a4a14aa31cb979b8720f5483e815498a810382cbf1c709c83c26a39cc1627fc4ff9fb352f1cd4550ac1fa4d25b346a0f3347e5f0d47a2f2ab352f1e343500fd19a25259e192fab3b45))))))))

private theorem closed2_6 : ClosedState 0 238 (0x200000000000000001000000000008404400000000000000000000000001, 0x144504000055d5048000000000000000000000000000) :=
(br 148
(k 9 19 0x12c2ea95088a2f82ae85f63a48a0a5f23984050f246a4473097c5aba17d8181fa14c6b7a9053b8b4473b9cfa476214145a66a12300c4a12e2d4e357a914cc43c5a8c63a29708a665f6885ef5609152d7479178bec12e58d4f231697105c96452758e8733b74f2252f8b40c0d0b915464e85c961fb33f43f0c70513b72d0c4f212cc56e79d1308962e0d25711222517068f28a46165c8c6ad2ca39752e3b01d710798d3c0ba325969c8390bec34bebb1a492508f8e3523a1325879c113f41e17e5a4464a0fb04c8ea3134b92f91cc3765a45344a202ee34e59330152fba5399d2f3a1f25c3f05a287d1c39c6631cb0505bdc6ff309cf4f465e0584c0fdd979e45f6179c85683edba0a0e8953c8ed2125b8f2461987c0aa728a5c24b756878ce76014122604dd80a097917d8f2413389b6a12c134e47cb693440322b883d743c834943c9280c2438dd9e42e0d231c4463b35a2adc96119149626163955)
(br 150
(k 9 21 0x5e067e9e8a9b9754e22cc82aaf791341a658b917843c0a84ec44203468d403cb07ebf1ad39187a630b69c3c8fd0712f139ba287f136580c4d3f8789c9609cbe7a8ad67888d4e030aa3fd3f8dc060f0f517bd5e01c686a4508c6a03276b05a06230d49c866422dbabdce05453bd48b22df9b7468bec458bedacbaf21380d9e01ab44eb10bfd32a63997cc697260a034b49a2292d8c173ca65c2350bec962a2dc548cec0ab243e4d4f1692c353b0783e8a720ed328a199143b4d06d593c1d89f2fe210d8aff0b84c9a13a2c485a8905f63b17dd568530beec4349e0a2291dc2c93083e2516d59ae23398dc760aa3f12adb51545473626480c2609a2cc85ebc229d84c1283f23f931b88a8f90bec9e0a07e42fb8b65c680a5885f6660ecb237b77093c7c2445f60a4f08d4c3b0bec6d1a9a2dc9e0a370545e662f4e03b621319a98840ccf54e4fb16386b3848271ba587c1e251785f60bfa4b0becdc1e8aab5382fcd7846a54b229d88a1387f60b89d3a45d353d7956ce120f22fb01915fc1d1283a7f12918554a01e3b6b2f17530766b175496e8a5d270ec6e930dc77165d4b0531)
(br 156
(k 8 18 0x3d1aa5c3123153eb2408c545ab11aa68c4148a0dd069bb9d73dea70529cfe1b06914241e034259c4b3e80d72673b096469d4c8067d118ed143b6729c48cca688aa67f1ddda1a120541a0a9922c466b09cb1aca89906848e206a55566b094503476450344881c582988d41e158d06e1dcaa34d6120f9760609315099e7cbc033be42593446033d459ba9c0f9905496626705c3e1793a3ec50b999645f7f22854244c338698c0a8f53aa317e4fd9296062961fd717b64458d130b)
(br 146
(k 7 14 0x1cc2e07d8a88c18c49c87cb11693c54b189c5a1ea67f0bf20988148ea67f07c7f0515a7f050b85a273fdfcc91cf4721205446390f1fc5a3927abc8e120a988d802b588c5c36028f4720f119384eaa8a07cc5324ff806fbc7fa8920abc14ce12028dd14172bc2f7e5f904c48f4e164b)
(k 9 21 0x62051f1381962550d35833055385f28d7a9c0a3e104fc4e6fb014f45c15ff52fe891094c663f8375d17e447a2ec6150a233050d0f2ec9568828512c8145f7400cbf2a27a331d2489999c34542f8140cfa152a5fd8cec62bf8037682ac4510b8063f5e67310fd42630a8343c3302854c6763a0342a8247244660e8f92a9b620a80c473211a655e3518c46f21e364b2f1e41aaf17415548b41a9e2f51879262f5191c930075e2f56a962c4ab5e2c5e6e96625793c2418a7c274f9a82a332316a59521f793b13c3e28c8f5e5e3a720ec2e9d012669dbb22d26f7a3034d67a5e1f0df62702a2f3123ad54a7296069ce172a86d2aafa7245ac142c33b19341b01934411f9b50e1a03f406bb4c80acb6b170141ff1d0906602cb99c24090564d7203fcc625e4cbf627ec59d98837f8f40a2e1b06b8c684b184c45a45916c122c463091c54353c3c1f1a62a711198858246b239bf2314f9d9ce49c2935cac41e9d2581247617a89319834d119a5cc4bf748ccd617ef44241435a5ea4e74b84ae4c27618a4d1c471d88e3b170e87636c61b814c21e07896664730919783b119380d24aafbc97018244ed617f91c11f9caff082a2330d09269d83cbcf43b0313ca3491248df7ce3dd193238edee5e7b87d3a028ddc4c69616015e437310368d108c4a60d051ec982311cbc4e0a96395d45)))))

private theorem closed2_7 : ClosedState 0 238 (0x200000000000000001000010000008404000040000000000000000000001, 0x144504000055d5048400000000000000000000000000) :=
(br 150
(k 7 13 0x1292c9a07152512582f68aa0f5783e4d2f258aa7e2b4be821d015b001109045e1d1883ace1c44ab0885e1d032423108c9822d72cc23969e13fa71210587259a8960f5481c2d0141e024b0d9083a473c8c5a64f110744ab353b8b18499e40f610ff81e2d6307239d40ece9cc4b31af39)
(k 9 21 0xb61116de45e3581f355d81ef35e0a6160f352f3f084be6c8c46cd927fc177605ab47e2386c1a0e0da5cb35223cea9c1e1f126160f02d1c360d0506c44bc0beec925f53084be4b830faa8185e17a4cb61e554b62f0ff97c9616954d436713f0312fad844bd0e069a3680bb18bb29b692439210686c0c1c19b181eb60a5e8209f21b0164f9d9e94080f4708a887224ec8330ec61081a36cf01e6a0ff98c3611d943bc8e2a12f88e0d1997c3c1aa4844be0d1b2c805630682e0d210da0978e833019d56c07ef45d27bb05261645ce8160511c1c210d97de56c0f1acf2623311eacbe01a486d8cbd143a81d2cbe01ad80d1796cd6f25daf888055f0e52ed44b00d7c1f65e914d1088e432452f14c33764b022a6195e916acbe411761d25af4e40a92c6079154e24ad8e42221c748a01916acbe1a914061af2019141d22955b4114904466032481c36ecd9559247203ec352c840453e0965a6af499d4c1089d40443ceb8203762f05eaf033e9c5268a0cebcea962287120e88cc84363886402d94b6082d981fe8bf20a0b2052c820be416a759945841b06e8952475903102b8d69cc02d38e32a7f09673cf613a882bdd1631a205ad0faa4bd20a158c733b9520dad07d8ad07da147484632c8d81807d98acc1f0b43a75308c8fd7a4168b187e85389085e591b7d25))

private theorem closed2_8 : ClosedState 0 238 (0x200000000000000001000010000008404000000000000000000000000001, 0x144504000055d5048400040000000000000000000000) :=
(br 82
(k 9 17 0xb60f87118b2af59b645a084056c0a12084059c0090b8cc61b11085720c96a5b01598483e0547498232da380412b349d780225116775c80828442d0d8941e1fcb5ec95e0111a4cc611170b44a117f793149a1f00c0fb3eb4d262325229842324808998e4c89a589a2683cd41d9721c0cad9cc22971d26bc92cb9318846357a1cd4093698e5c0f43af40c87fc42e50d793592c04e47500b160f31824b23fbabc811048383c09026edd4b49601c3e12991c4064a4b00ec24b3a8971c4c5f61343ac2750bec09459d53236b8de494820162ce52ccfe422393fabf12b192d84214892d174e08ba808a60d0d5663220c82090d464840409250d40a754e9344a2d6b0140e2740e83010bb09d58e1c339ad66098119d244a0c2a735a0af4044a008bda916391daf69)
(br 146
(k 9 20 0x4a2d2468e4c12548ccb60d9424911b19dc663e8d56c1cb27bb5457a89dd848a121648a555b0c4970a25bb825d51d66124df97191d8a1fc8c50e1257a1dd42fb2581e5c35c62c66e98c24b645c99525f25b9413b2ea0258d721b2f04a7d75288ccf55b03ece28e0a00552ea6aa5cd9438b43e0087fa46600cfe8217dc8978fc1c0f1260f807a40de68d48e17dc8838ccbceb46488fa3119b1b1c366c8ffaea0ef22712f3ac5828882d80d226fe8c4140e3e0896a41c38d414069a718e29a6606dc44607498457346388e2221dee53714208fc065f71c3abcbc8a21c0612231a80623005d7094963172593a97c07df2625d8d46220205f7c6012284d38838148a012fda80c09b955093ef4c9547280818e25131d74b01f530bec9a7d4b0d74b43e7a640e33631189a233ff198abd1b25046022f628c45e87caa5a014b670b)
(br 138
(br 156
(k 6 11 0x27ea9da52a0d06636213182453584cd434e120269cc2b93b18e5f2ec34240e4b0b0b62302834c6129925cb96a350e8cb030e80e0b359511)
(br 150
(k 7 15 0x2445a12118a20781c1b2216c5a1e090f81f229fd210ec12805a39e3b9119a9d8c3b18f442d91198d835c8f7a9c6a314b05105b20b644367905038054118b58a26a221047e015125a9c3537f53b5207954c21f0c4961b9101c4666b63085a61350e8ee3328d1848451c470741e0e4ba1)
(br 94
(k 7 14 0x2a82476d50edab2a0b3c8d45f80d3aaa0b931b642354706b8e360e108fc061f41834031cf221f5119a0882352980c5a16590248ec60821d230d4e43fe39ddd8c068482c6e568c1f4b98d468b4a8c6a32fe52e5baa94f2a7991748065506879a74bc88cc6c2a83f61fd8d484c68b06cfe6d79c105)
(br 104
(k 8 16 0x31b442e9d06337d95fef5d10501fd07e47f693610a6021b508342e488842d31998662e9d274dfa1668b8c366307e44893fadd0d99db82d381c05b0bd433438ffacb144dac247e88713e437e60d892ee3312b0e383912233c8213186f1c1c771da54cc3691fa6a0b9d0d47d140b79dee174e8e5383f96d3ab4e3dd08a492107fddc391b29d8dea6616d22770d818cca263d114ead6898644217705a4239330d01ffa75915eee9506ff7749b771c160fedee0fede6c2935bd381fd5693faf747ea3d18020d06cbe2f9243a4107492d16390484042086cbfba9d538b82ea10dbb12437d9246266170168fd30cea280b1b1898c38b558c36a7330fc2e770d0597)
(br 79
(k 8 18 0x34c764b170259cc58b54e173aa30da1630adc0c8586c4aa34b0d4321b45104da830e80f88e51ab6832621b2d03fa128385d52453ff425064c41407a8aa68fa4011b47696a3392dca1351f47107829122a4c620d44af231d3238960ca2804052283cc42c77b71160e0161016516d1887c0a762282100a292352da4797d100267258c4bb57a2896072287fc2c2081dba027f3b00a7f1d8055a06e538836b89fed4021602d2d474407078140fad458014b029142d528e1891d4e3e920b4361d3f8fc843e3fec010b8581c7605cb9c872411848e2ea7039148c350381447521160b2e6112e050b1d59add46a77133244726b0053a3338806fe1f495f)
(k 9 20 0x621a3161fd99806ee42ceb88bf22f9c5a2c15b0669d8b309145d9c8c4c2b72e16357456e775682c8b3541b2e25c1a33314b0db896c141096e9d3b814d6b542970586c1d058cc8a075240b455087c84350c42c033903295058155a06fa960e87c1e05058ccf23605a5c1e9d5f1241d6d1ca92841c0083cf3768718914189152c033a258058346268c44fe9551c8a66f70cc1c2daa008c556455487296d3970510b5b8cdb5564903cc416e4a305a4bb774ae42125b98280a5b25cb82e9c60add2c0a0f1241c74a443c070b22822abe4cd520531b90029645057ca387f57e66c2b32dcc20ba70314525dca9dcc0cdbaa9bbd5058e4ab4b08f77232e7605fbc17aa2f441f8952c8a1f40c4a01208b68a00d2c8a411298e890a0712c0add0db88686a0d038c4315192a21615b08b7e16eeb8a488c2c748df616f300585961d9cdc87602c1f974e882897474e1d91566118e2450b1d8e7441aa79701ff2586cec3b394588d5207fc8a0501e84c2ad354ba38624529c1636555f93))))))
(k 8 15 0xaa068c65c08808e44a12868c42c01ab0aa2308eb92f824b44a9a665c97c4233c2c21756d558080d390341f8378c3fe210ba30416d0047e1a31970039e27d84439410b4226a06aa85838021c67466163904bc6210098c73462f763343c07fc021e1d00504620e0089aaa1da0d582404346766301351444d0e96a38064241f46034e1353a0d009c68c95a4558096907d1809a3a701b3))))

private theorem closed2_9 : ClosedState 0 238 (0x200000000000000001001000000008404000000000000000000000000001, 0x144504100055d5048400000000000000000000000000) :=
(br 186
(k 8 17 0xea3ea9038544a84722074440608f18be089983fc7c1b8887cce1d072f1280f76150bbf82a8c42446712509425209be43a10b8c5bf7aac0284fbd2a673d07f8f8ce3111855344dbb1c4467da92f0ba98464a9bb6c913bd1a19846dc8407cf180288bbc7f25f0aa68467d0add978fc6c413f81f2311cd5a7d0300c0f9588d8683f4d1280d04c56142c6eb302a7d119dacf84b3670bc260b054b)
(br 82
(k 7 14 0x64819c9029e4b46112a2c2a6b0a67a07338496609371243e0ad202a58056d9ae44968a07a5a120503242ab71aeca6028dc124b66152580ee10492d16340387efc0a2522acc2a33a583a1bf41f9673e92c711f424954c4c02b49671a1304d4cb309d49341a3c80d1ab3109f41f3f89928548a4b75)
(br 178
(k 9 19 0xcfa2d12954088386d6285474fa8a2d53154a1628e8126a110555a030c81d227d44a283a451140c7c6c1d1dbf81e0cd14fc6d0307ee2151282a425508c2868aa07c2a7d4553019120f2283e3a3601bf806039dc0b3ec088a42120f9886833558fb8d8a0d11051c2067108a612cb8a980a7d1b07185371d814aa1a0298a3a2352044145a3f3a9540f16956a48a058255a312a8a8941f628243a453e97e7d71968e24a1299d554c4c135d81c14426170a37da946e051644a09bb5ae0a39894864410a284dd4c418dba31514b9ccec6fc2099559c257b88aaa2289484250ef98b31057104c8a189d41442fa960fe6ee2030d9244a719e4425a00cf2689d4842501828d80528b68ddc2972abf8f819215aa283e59388b90a054bb300a110480ddfe170d84a03e0a0903876d5c406171300c3a8a229f83dd70641a539100fd2a9e6441ed7528292c262a70adcf204c1a1eb31101c8a1253825d417879ac17342a91448f08cc0e2a760783566224ca942ff1d81e1d09acc441422bf86c150d090fe3d091d8148a11753569)
(br 98
(k 6 19 0x469ffe12aa9c22b3352cead9679691e655760fa9d2c718340e59a590874f2bb670cfaa163c92d14188578c8a6b8140e058140e62961692d66816713)
(br 146
(k 8 18 0x3d375c8c423e3037308f426acbc7e1992406712500939b8cdc6a2a8a0c41c8a248d4542f03db0c47304b278c15455481299d71d715ac1ad62356d9c765920a812a80cef018c4bc7e3e03b2c07cb6d42ad6db07e04fb8e0d42c388592acca70388c0b99553a81b81ec6ddae3d35db2c70b3a82a580a55015c4188580a123e230b91416aa8152c37c9d4622d34a14332f83f920b14be756b9ae62120a03e66592f84aab58be590480540b58df1df42d0fb140be9a739150882195f989688cfa176b1a88a980907ae5555a155de120f56ae4bc3a3f1543b522a8aa0e2a85acc7c0aaaacd2cab082aa1d03a125e851f8381e071fd480384a5d550a3f1f5367)
(k 9 19 0x541a9a1f189144cc58f56602a696227e86914d30120b8e3d0556a8a6e6383d580755408cc1984828b5229c4fa6f9248b54c4101925fc049154dca030d8fe1b4581e647c0322b54fa310dbb0b622bdd32253e8c4313e96eaf1c31bb3b1144a1ddd90a62b73704a3b6ac29542c1888c3ffd383f3de1141e9da9fbedc638e1980d371d877ea195382cc47b76538c49ff35054b07662350281eb32288bb2c72a8d5a76c5506a6512157bc0d4c86dc38ebb4b00a6e4295422d3b79629954530508a03189d818a580c0fde456389625e39154c221b0507c6607188443122829083e450fc53452103844dda5ac0700c550ed48b4852a8fdd87e960383e04aadda98aa1a00d0311875678e3125b4ac4859c25815a21b248a81b1fc9245a674291846fa388da420480709217f0ca081a3f83614aa1b01f99153b5416852add8180adcab552fe1b2687d12211fc364d0847c7f2c51d0111da9d487c033e828711921b326412db35a04aa332ec7c244450a06090abf8eeb942854aa1a4bcb0142a54f08031e86a24a612230edde36aec0cfa0b11821018d83424df24c82403f0907de3ec492cefb4024361d330f5de1a489dd72be423e8a639f42dcce9f85960d88416b30cc934e0246cfe1d1f113595))))))

private theorem closed2_10 : ClosedState 0 238 (0x200000000000000001000040000008404000000000000000000000000001, 0x144514100055d5048400000000000000000000000000) :=
(br 108
(k 8 18 0x12ccf1a89f0a1d03496a92104cd60a4e2580c124a096bce31300834fcbf0ea4d9a0683c427a07404a64d06a78936b1a9341aba052a466ef3fa243626452584227228191f90d486c960daf334128341e02a93d00c2167268353c4d132292c0c84c06fe272c515c6a90d834975e1fd8108d6a0325846e1304ee1d5d21098460d0192c94af028010691a7b84e121154a78702ae938a91b0684e55533f8309c1a018eca64b230064e1b638481d131093ce5128188d66c600862b51cd3a21278f5ac9cc91889c9ebab311170028377d89a228fe1e53099344d00aa43fb024b094a64b8303338022d0fc0106c19a90827031704e1f2a8b4024d2581b5c69b223ac43fb268062308d3b588326b58ee5948ec9aacc770492a340c878d5146693ebdb28d0579)
(br 104
(k 9 20 0x224620b82f664518a99fc9918a243103a1d9afe0be44a2208f69c8aa6189b8286c2d03cd393e45a0a0722978213feb93c0a2d0b4340f0e5989f6829b96445c9a1b06802450c9ca0e1b06aa80a87edc6663a71b8cd188ff5561b135193c14912641c8a2281c1b56310532fb318c390e383e53053330087d543a5bb25163d2782ace6445cd1140e35c7c8a0fd310d9c2190993cc22a864c2f207e482250ed55fc36e50ec3413c640a550647c361722d981a45cd02f1fa7312104c0a00d9b941bafda408040e40f2a0c620ca28911703f40a1f01d154c0b6c40682190d8418172aa86853a766924172281cc4364386876311921c7af1541f48c483b648263eaa3100bf8aa1d5303d17d7a1c9c30a78c8c401002c232490643e8231c72111f208101551fe3d886b381b56b24c226b14380319b36dc224f050bf915b85a391f1370934c44d10b840a766a074cd222100e3a0c91f28a198ee1b07519144d4887c8bc26a7624466511ea4c0945ea76a1f9130d8015f898262f0d9ae699e453b2782802530dd9c69ca190d966264690ea33117ac4d48d09acca60d0d8e85eb305d8e46d985462321b21a1)
(br 88
(k 9 18 0xf86c2e4bb318ce6599cc1fa55030ba068187a2d621cc224fc153d9bc82c86d543d162a04c7f222553899a93985a1fa5030a81bb30784c44719303de4142c4343c0f4384c1c1346acc4e1f038280e791b1d0bc1f939a1de613d5fa050e1af25e5a1cf34e1cd4542055492cba25f996e79a7c7b30bca62d8bc0f916c2a07cabe5b45b0ab98742d175ccaa0632f4c7b661e17952112e800c381cc8143dac845d03c9607c964f662cd4c97030a03cbc140f17b854a1b2103c9a051d04c0a4b8b310b32f27e3b842f0641ec649865c2e6066387e73599083206b61adaeaf0f58a352629884ffc22a2a4030d2e87bc83583c666ff2597a94c40bfc62fe17a989a28079140b66732597a9462399e78227306942139f08a87a31a14aa4d0a81f4b223449782470f7cc17109df85440cec18acebc58a1cd7829ea501c2aacd440ea1270e83a3626439e766315d39)
(br 164
(k 8 18 0x28b08332dc384c2a1e2d92ce40f59032210e85b1c8c9249c1c1d006321b1c93896bd741eb22a12389974130dea83a2d4e0393487210e968880e171aa0f0706a0e0f132d25d28ba5e138757e2f498179985d274622a5b305c0e1512839aa44c1c9c6b00c4c2a0bc26116b578543c4db35329c1e5989c221545898d92c140f1292c28f0b9c0f0a8e41c0b0e258943a0f1de4b9107829781f0676cce5b4a76078473b2f0c81c1cc2898132f04c9c960aa545)
(br 144
(k 7 10 0x99754a3381f65d37f53d464b16c0732c4c44010686fd37f82331c5c3ae95e8713b5e8737f916d7c210a151c3c1bb301fd54c88a90fe87d1496078d6950e0d485b64b2bd0fc29308d1801a0d7a8c1e357a95ee187473b)
(br 92
(k 9 21 0x5e26178530080dacaa225c4e6267ba79383431d4682a71a9793c84411ce4f17ec22156b536304d4a37220a62e2600c4d4b1609a9c7ca20fb08c6aa5098263c44dac2baa11330a2461444a410e8554d8c1a4883a155306908b623548d87f630a86c4c458f53fa5f3186ec598c1e1c26a7a50f027c85fe9924c89df046a0f092996b533c8aa151335cee9e1da4c2653a545192351b14f6e936b95436820022da952918a60d030f00f993cd7a2ae803a71d8e63b930899613118d8e203139154c270ed2679018f914111284c06becc13db84e3f00b584fe9440c3a272a8043626cb2457e3b06826366a28c1f98b1e8796e8b7880c046a4424d71019ad980f179dacce21335a28b335609ac8a07894aab3035d8d1ac3517a4e9c4d1b24d1582b30333897dbbb84e01254b)
(br 100
(k 8 16 0x1138d6b307a1f844b0c2a71925b2406943d2283d0e73258aa7f25b6978cd3987883010bd991a3ac91840041d66c31aa535112cc0e12d280f1a81ee1529686c4a1a4381c9d448c85648012131878036659a59c29331ab4079df852619852aa28a6154b4c29303fa2fc9ccb663910ee935987f4aa4b4921154552f1389615443b92c02b30c954847c439390efe1388b1a1a4b2941a4b5104b4a3e6a14d44740ca90f85e319445a271acd47fa5030d475920e2cc9c068a1391bc84a0198e4b0361e45d74d12aa8457f068f40d13c392c075292dc226a2c69a84601004d4e6420945f93d04d551285c5f6e66bd1d15)
(k 9 19 0x4b3faa84c4e00d1a2619bd047871a908545a55098e82f019544e264b5307e6a13026b7422684ddc6c3352a443e0e8b82233a9003731187d529ea31e9641f10d093842171185b5246bc8d952030bb1ccea633abd1a354bb3a700e175448dc2152f8687e1570a982a790f5c2ba331b047c60bd346d6c4d0309fa0729acc12868fe1ff318aaa91b29918d729889644d228045e6a2b7e22b8c2a0708c7e25094be062f004062a1a0544446630251fc918569d4e14330caa423019b43fd0a8458d1a88fc434d777abc8aa63a1c6452f05a5ba501aa85b119785be3557900641719691c441c3d48e22145b2221d4699968bc35663c8b9a206b8c44b7522295f225d0e811e12e96ca53d0f46a07472bcb6031ddb2ac0e3d2e9dc5d1ed28769c04530c8f4537f008bce62a421e2092c2609a9826c91b0bc533f92c0cc9210ad08b6008b6b6a42dafd75cc20808545e450aa0742ad803108b684aaba737f0846c01cfc2622232a4942a2f1545a152e826224599530f6b07c9a1712c6725a7918770aa38f4151a975acf21e45b1))))))))

private theorem closed2_11 : ClosedState 0 238 (0x200000000000000001000004000008404000000000000000000000000001, 0x144514500055d5048400000000000000000000000000) :=
(br 151
(k 8 16 0x732dd48a1538e5a5f25cfce4fa7f3c47203c131a332f1285415055d51a0907a288d5cab68c4f94d1d4b646a69141fc9c6c47c741108c111f62ba81c3a8f8558a4b0b2ccbc169fdc659138947d8a123a9663e72038e5662dba9662f1c8947d348a538bcd63d58b14e93fa04a2db62d487d3fc09443ec09478c5e3e1ca6916fcc50a91474d45b598bc0cab5d40e5989c5e495b0303c8d6b95a4d11ac92fecc8764dd45e2a02a4e2d7507acc441f2b4f4ea5f145f420a68746b451509054a233712240fe8b512b34ff81fea256c07ae0b7465fd0fb966446a7fe049d532cc2a819f3117c662fa29dc1e033882fdb8be34243109fe418da703858ea711985b75389888e0722be81963569d4622a2becc3e711f41c62151109c4ae322b149a07093505)
(br 108
(k 9 21 0x30a98bf5a7d1f4fd92008b45948a989c7c3d539983101855fca63f854278314cff33260a418be0520c9d665553170aa0287c02fe223903e0104aa8c50b4e154b58a631287c025f21552b3008090116afa9c98272ce14aaa62f5e2a8038371904da0c40655113f128be4d0f96a99fc3fad4aa030aa085c318450655032d4b520eba7c254c145326a0cd4017d38f25ac7f2c54c2e1662e83533fc28054131d3e2d00a99fe041340c4d39533faa874dc208c50615052f4d4aa1187c02037f0eed8272a8dc0b7a7f002fefa0a954ffb6c909d8a7f1d8909c5a005850c938b87d662d14c4d319cc9c7e2d2a888020fb0304e82610e85c0505c0a3a0631091cc1d188b9fc545a812b58901303aa022d1cc5afe1d0abec6893449349f21f24ccf95698c3e317d24c8c27ea4c17278110606c900c4726535511a1fc9c0fb53035e85fdc903f2e71ebe81947fcf82a59ae8d278e40289cc473b61ca043a553715f168d0945)
(k 9 18 0x143ecf4722a8147c01f623c70c415057a5a2ffa0c04deb240e39179a88a22aaa046a2296415e928a04f4312f144be49228ec48b3a9204aa821703a0c3a07a280f94414248a070782207a93d8d01c1e0b311a7078ea0c2a453d0c42a078ec4b968404a397c4103888540a878241146d9b143aa20091d560069c441215a1294070902854cc0284acc660494422c63e1ba841e230ccbe128a038441e010480c517d418c44941e291af11d16667030e8f97bf94eb3048026631548e52c978fc4e3d17065e27f7d235142f538f42fb30bcdc8a1e8067db30c40e724581850334b9eb34061200424e239549464f1e9b91a8117b32cce362aa024e4398cc11199e848c69c8ab10f45aa919d99a962a9013669a588f91474b34c8d4bf7100e14b37724c6e04fa92317d240874626601a383a4745024910f8883f927f4be1d33239e82851392dd1633050f6143a1982f611e8ce143a4616874449d5980d543d4c2b52e9385b3228142a960280d7a2ffb246a5508e15052ac1962851aaf4af078e90a353112462ce0122c480f10aa107afcc4441c189352e410903828123e458d0bdef40998443324af4b618889f78c416481c9224be808225399c62cd091f06205b51a80f5e028c41513d7f1a251a8afe1fcfaa7011889c453e9f894072d1fc5e1f17e0e33abc05062f0f004674e5892802c5269146219d389606144546a9c45129994e3f128f8e9deaf0b407538f8ccc40245589a81e8d5382554389551a1709228040f9881c4fd332382a98e2330296c811ae620705454b0b)))

private theorem closed2_12 : ClosedState 0 238 (0x200000000000000001000000100008404000000000000000000000000001, 0x144514540055d5048400000000000000000000000000) :=
(br 142
(k 7 13 0x4d03388c8a631251d4ce6ca54eafa2318a4833311e9d47549866baa5d909ce21b12c683601b3cf8ce3257a6701d5a067d1a3149211650a032bd1a235b9e8b2766a18842e08362553e8c994f6eba3d05)
(br 163
(k 9 21 0x49ea8c0a17628019543a0511011897c2e45af2949e750fecce07fb3899e4552a12f2e9d4b24fc1796b87a4f04914ef050bcba4517ec1ff4f7cd4a6e26526853d1b8154a76019058a71048aa9a304053d9e343d5187657dc6a965401548afb1bc6b4c5485c5b5e5e390371daa4be3472954506e9ee70ccbd260a0143702b8802c50b9080a751b81c69e9765c468f4049a2f11a2f01269b914072023b5e3188c665e8dbf0a202390051a371d88aa8569f4045e063311a372e808ec4403114bcf2c60e9148e143c5fa4ce2853d2143a0f1dc2f972a83c44429eaf8067d59010227a7104671bf1c614365e6607b2218c5c3a1b332f2e808c69e9765c146107e54a711281f99707806044e2814f42e3a5c0aba3100338c6894ce0f4f02bcd4d3811014b25f4e07f231af165523d08c69b8c2761eabcdfb5d33832e62449a1722f781118d38226e2284c68ceaa179d49e5d051d40501979d86e199d4223208824ceaa2516d7e386657889f47f5e8747f0e88c28ceaa43c687827c86764c204476c2d3115535e177534ca72f338ceeb8e3ab54ce8d088782f0f2b760e87531809040c5a71718c431578fa95208b69c8a0f2f0945e578eb5602f200c662271118e436469e73c0107ec3645199d6b40c4bcea22233c82a68c13c9845e111ed391a2d5491466053b1c37e4575bb35)
(br 178
(k 9 18 0x3a0e81bd45d7115e3a3998c0c9673ce6811d498180826a08043a060a1f0641f33a08940c8e9040d7a1d46e9e17904aa711282bcbf801628eaf43e410323d03d745e3a830641e6a772a8272886a83629246474aabd09cfe5541a9113457a09ef43a41a971210744a17fe2203415e8016ba092ea74f8644ae2bd7f170f21e7f0cab4e28a17984b2173f894270c8968c1087d043a1743e824e25053107c8a0f8148a7a75014ea2f7f1143e255a8bc193faf524032288a321d0ba0908bf0f93cea2f7f0e6437a031d45e8b8e00206128ecb23a4e179f0918b4e450754e1f22df8665f0882893a711784456329d26ad268889abb0f91406476a48245270503022ea712a83c6e018f85c714505d713c4453e5e7505790bf2a92b54e6296b88e251110b83e4a420280a113a8dd74c4454981466f5308c217278bf2f27d39e9d4792284118df8bf2c50191484269793cea0b8e1ba5e750c83f49a179f091b)
(br 151
(k 8 19 0x883d8e04b097c31e4c3eea172297de43703fa0fcd385975538df6c5f63bcec83ffd4bbc2e02a54a11725534a935c708a350e95655ca049c42e1177b6c7f2b200d767a076b6971b9ea74728a7d26af81e37074322503e3abe112133064a9118e4427d95492f0061f2f2795e05f2e0ff538f93421044bc5c7f20f91524390b98f0830d39d41edb2fa7e48f20ffe21208bc2e235ed91c376c903f22cfa8f69caf648be4c33050ccea2f498337e5fc977b66e3f907539db08b25ae921447c8217315d07c4a12e4d2895752495e5e2c9282f1ecad48412a8f9344a66129d41997a497c6253ae8282fdfa4c0a5e2e0ec4266592f83b139c9540b76c9db9f)
(k 9 18 0x2e135bd1780c015d8bac9bd050bc00bc99cbec917c4e2f1d0bceac90665ec927a565c5d1997e9c150428889d40e23ece661162905065eaa0e8c9817187464aa0097c4e009f407de0a2f9b4ebb602a843a189d464aaa5959f09ca72f006a91119b8c72313a8c84eaa6a20af48a254fa5e0aad49114d12497c045f0b88cbd92750f0ec0209549c495fc5d2f43b5e870b63a3e2d14e750d61d5e3a021702514052e8477a2d0085c06aa1876dde3507654ba1143a5f2711406bd0e1708a4efa1e049c4fa4a0b55eefa73380109402ff4eba390ea451917d044a0e46141abd56ea9edb014eabbb32e368ccea13889143f241139b44eeab2f80c3e45188062f85c3c3e557f0e536a08b82e6622a48c43e325e2a87b920e9785e4a5d0bc257f0183b64ba8cd5a3a20af8087f3e88c044a0c2c93912edddd48be1997eec5e7c25294578086087f74e37afa95d34cbc0a220ce41a927129224f04ab445770113d0e0f170740645076f58243fc3fb22a08947c1babcba9f49b046a320aea0e4c2820f00882fe055f792109c1e5f0620f273a97ebc168c427558c5740fea4cfee512815d6bde41d3f85ca93f879dc4a138c978fe1d352acfe19093922f1f04f92253e8bea42f578e85e9a179f89)))))

private theorem closed2_13 : ClosedState 0 238 (0x200000000000000001000000400008404000000000000000000000000001, 0x144514541055d5048400000000000000000000000000) :=
(br 92
(k 8 17 0x31c665e5e8cd26baaf0bc4b6e6495a0b528d8975d0a82df42f6686f7800f460c4fb1994436ba620034f627349a0c173e2e4bc01c98cd756e0e6712519aea94c634094a3a2935d4fa97d42f64946a50554b26b70bd8fde171656817fa66de44ee48bd5aa33970a3269218e5cc400c465f559918ae8e697154d5389cc54661aaecca354a00c1a5e5d139885a281b639142ff4cdba5c0306989d96e5d46a94f48b27b040b6393402cb8d0c62307e5ceba62370e600895b28dc15d27c98230aa0fbc06c99f75)
(k 9 18 0x1de6701aeda56493c614a93d828e9739114d697af11cbc2ab6894472f578732e18574c760d2f6908594911592612e8e4644a0ba3f2283c6a97540d018b42ec90d9920317a48038d56929085e38a34160e6a6237466d15539a144e3147e0113c6839b463664853113e5819623168b748efa4286c62335b24d6e673d31d1a0b7618d68819f4b7320a82b1a62166386cd626836c4a14708c062340c2cd4be9c9f00c1a5e2309331a547e5e16058b65e277746a48024a82d3e8d19a489564004668a5e250649fa249a6dcd9f229c90a418fc6c3922a693e2f29a36b40cc93a5126b9f235502a312f1180d0bc728ac9cd116c5540ff0215399f1143e1c914dfa5e311f463628d4909403bb4cac462c91b212bc47ca655f8f4a0da65920dfa61e1470589ac90072600c4611b0b055785ac26aa86d93628a7a325629f0df0a948d9905fe1b2ca294a114062be407c2c2aa3111c27d84e0a8fccc3fac33e7222815399f0b353b0af03ece40446017a272d52b4175e33abe0c2eaa254ce996b1091616eb48e370fe952598516cee42339ab9a1f9972c69d3c00676e7c7649ce6fd0b6151b4feab92d64b8dc6fdb1391281ff3e1aa165906c4a6d279095459084544a2ca795724590d9572c0afb392d93c464a95456144b92e76b1645916436b67312b0d8cf8fe23168b25505808060b2a88c94a11395447babb263104e428117732094d733060d228c44e0fb0064d1883f4535e884636a42a28a845857d8d75))

private theorem closed2_14 : ClosedState 0 238 (0x200000000000000001000000040008404000000000000000000000000001, 0x144514545055d5048400000000000000000000000000) :=
(br 176
(k 9 18 0x9503aa4822083c148a0eaa80a9907f28e4004061f09059e4090c816c41e8211c2a1e0903c2df4093843c7472fe2640cf2330669faf4691a339924416f20e488d6af4aa29344722c691a6b22a48cc4d71b141d19a441c441417faa55aaf028cc928d0f1c8d81e274688e8a4c83c4ca68a844923639114367f1d8900a0123a283a0f489140c37c968e40183d043a03e4fa0309c06a202fe23809bb08838d8061b1145492111c8c8391508924070882afe951dc50e21251078972abf914451bad01444f462bf83c7202a9c6ccc66875321201ebc0d849143fb6b4c8379a0a391f21024f20f11c0509078024d1105fe115d07e225937c828824141e0b015da48122a889647c0c150df22d00c11090a8283e352a3a1182c221911a1e03f40f37c83aa40df4049e424d7e2b8c1c5b848061d3c828f9346c265ac1e0a8a395303c121644a39091f31)
(br 164
(k 8 14 0x1e3a2d41b94030bb0fa96287c75fc0f39614320f88225331c6a48a3a1a3f8340f128ec48231fa145c0e47434cc170fd12398103c723b521c80c7c3c5de1f46a08e92432409b43b0a0ec4a2a985d0b878241602dfc4d03229a215089c4451284c6939e22d0c83c16a083c743415006150f7282a82760a83a6d410546514033fa489435875768a27ea9c2c0ea0b944a12a60a0c85c411f89434fe0e80c15568ec37d89d06099705dd83a0317fc32898d0df25d298b8170922806450c8583c34fe0a0a63a3881cb8631c8189c5a891902495ca491f21)
(br 92
(k 9 20 0x3f8c817c8fe342308d1c66717f016010f80e66fe190651a2e42821fb945a11c2c2afe177d03e925b50454aa012d80c0a83e343b05a393a28a273268851246a380b154161266157f1d1348a0f08a068e748df62882c838ae34897603c32a29701a0c795b56f8a451489032ad9544877c534541ddb8030e8393455a22288ba2129201f24109082127a2293454cc6c1b079c4fe05f28a091d88245710943641ad0ec3cffe20543c7a4505a387c2a808943a075044b6a4eaa5c41e151fc8ccc470d968824500806ef4986c8a8e3888ccd254c49858ed4e0f2b762f7d892514276eab41648bb89751398a8420b330163d1da880c3fa21222812951281f14332d024332fdba123b9ae21d83ae61e1a0343aaa3588d8e361f86c06823980c36208fe020ab2d9af55186dcd43fbf4cf8cc1c4403d6813fbce4263a707914366611a213f8583c0c8a3c83c6f44330d5d)
(br 76
(k 8 17 0x232dbd43350b1cbf468584882738e82448bb96c2523c99740f3896c761f248e8b6ad398ee140fc96c2c0c5b1c43e6ff0ec164e02d26060907c063a421c46615254e936fc6c8d074060f0d428e2662e1d84e7f0c80deab6018641a1b771b9745b4985aa8381255254554bea878fec2d8dd1ce64c90f62170b4981b588e83a2316fa6fd26769ad62aa122c9dd0a2a9bb543e8c0773b04bf2bcce953083f2b61203f2ad5b971b9740e83fa9706c4e1f9095905c013145c950d0ed88589a095c9741e19c5fd4a8492ac70f0fcea87fd0ee54440b1d85fe3a1d6d2e1109933d)
(br 169
(k 9 19 0x15e454383a7f069145d84914dfb9a9908e067f2081b51398dfa1ca45e7322fcaa77414186c4ad60bc723472048a8aba2059ac6fdcd4511c4a0b2e5c247d854125b23e6dd8381bee7c03208761c1c9923dd9a23ca5f35147c02e5514010c8945c3f0d00b954543a08741508c2998af4141a1cfa250d8550db08aa066d0cb04030b4521c1c12849153e0bcd3d00c3a05ab522fe568c862805c206c609c06c6e14917e8712858ec547fd11b44a1550a0625ad2ea851c1c3994dc28a1b119990e254b8030a838cf84341d3f8345abf03fa5542818948512a5c4647ad21cb6d131859e8038bf2911e8aabfc8e5b9b95bc3460dd45423300c66be01868b87825070f96a0d8ee288a410748236760e8e43617628343c412a846411b104aa0f008693e445078ece2128a8c818e63f3094b9755a7a37fc9adc24a285c4a1d3145a1a3f8a9d83c8b049cd78410e838170725076a286cec16c21203fa5088ce20e16035142e76208741a1edb2a248494103e506fe112e697450785c4a320ed2e8a411b6b0da0d010e83afe5567b1)
(k 9 20 0xfc8ec53139356a2e0efc4e20f0d034463b58a289a45048940d58b6832417f7d0767d6583d2e8a253f8d800d2e8e02157f2351411c0b28ab5b4b25f01268192eef4c81c6e8a18d5a23017f114fe7d155300c8b06122a12e97f606330af0868059c8f404548c6ad398093576a68303124fa1102f903950d01c9419170e1490a8654c1a8a770a3f8b67111a0d14890ed3a0f26a0d128a364197c833b0307cce12534822a71088681bc76687e170681d067f438490a3f4181659153c879c54d542f99c2d5a732380be447225d17e42d5a3ccf4ce1204a396a791199c8f2eaa22836894060923806220edd54c88675a80c1d529213aa47d540c9541a8a0b9fec44b0a0182e1c7d0945fa896c5f9550905f2fc96d5a035aaa81a4985453d0830de3b09ac17327726094e21612cb9de974a807af3c858d807e8c666161ccbbf8474b8685dcd03a140c198d834e6428dc4eb91e85a5c541b6319df44d4b88a6eb624bd55a466388cad6d19c2a230685dc32e737f0f0930b492aaa43e39945525d998ff42574aa43e2a82a4aa20a998684106a8ab412150fc69627f058ce950f08824f45502409330d450078d4a87fa1e88e7801ad8a2c776b122a5ee4e919d68d9d8767f13812071145b1f3b551143c4a0e43c628687c920fb11b8901c7295228722a228ce7243ec0d8c25bb0cc8c2d1c801b1a1544121507548723d169997639038f82a39453b531d))))))

private theorem closed2_15 : ClosedState 0 238 (0x200000000000000001000000000008404000000000000000000000000001, 0x144514545455d5048400000000000000000000000000) :=
(br 100
(k 8 16 0x2fd0a42874344286a240d5318c75e40a8389a075fc044e0743fa85af03c4fb604e150776c12afcdf707bb648162a8843a18e483836150584211f72eb9f76dabf4c9737e807af1398ddf3cf8f71f5481231138540f4586d27d21f0700e62255855e1e590ddd80e2dc9e10422a010044e0703a2a01af43b0b840d8e8424e01db34e54275f8040a8067d8459e185a33252a49086ec1e06aecf2153a9aa281e815799c427f209cc4d0da432259150d90f210e86cb47f0d8a9612d350ab5e0f0a8916114436ef57878381e8af20041c8a2dc9a5)
(br 186
(k 8 17 0x9343874124044fb6e55780113ed9bf6ecce15e1a7f01c909cd4124832a0e373aa8dde77dd80e19887bc6a03caa8cc9d53a8a988c2254bac2208c7854bea2781d2ace192150727aa4061700802824201aecaf03aa57602418100cc697199340d1c32e4dbb4a808eed8780641204c4360aba8427f07a04ea369fc0725ac10ba83c0aba81c62f20e83c0fdebb01906855d44e0f03e4d7d882106ed89d62af15e023f5de48613aa7a8c273f866eca5070f55)
(br 98
(k 6 12 0x459907e59213d9d0ef20545ac7db338a263110d86fd578d4340d0b91406c1ebfdc6af205c8a2a2d0c22a2d3653c37243c018e88592351240fd1ac3853648e8d453872d31)
(br 90
(k 8 14 0x4d209427e1f8d86a7f0dbcb244d4f13c4f0cbcc984f23a88213187d7a1c0d26a98e8ea068835e7f21c8a310ddd80f2382d9792751149e7503c3353b2437e2280f92bb00d9289190357ac949852706fda90393c5789d0e6b0727b088a1387e4f7fd93e41101914b3a21925a1a214102ca61fea4c90d271fc381a459848a5f06938fc45038825f9d1add80896d497c164503bcd78780593f4cf76eaaa77abc16db15e1a5f3580e0d531b61ac7036bcbe42f203f6cd6351ac8f5e870afbbdb439ac614f8536c746e550490ff9ab4d8e0b937503c0704f90d29d7962373a94c74070c8661e6481ce17507d790df8212f8dd9aaf649d434a6aa1b91c4f75938b01)
(k 9 19 0xf0764c4a98806970f0b048124700e7507d9c423388591c6a090dbb1d4627f0491f247f0d89caf0be485ff16a1fdc332b4b28767470385c8859c4faa092e4dc0da2ed8b2470f0ce0f9787578d40f03c1fa6b1dc2230849080306c2c380f6b5d916bcb12088e1e3a2bc045a6b35790055e670a822fe0d1fc1a872cc9e4babd4c11e4042d228540205725ac6ba0807b6bc373ac98fe03d055ecf79648327f49030a8b9a84b21e7503d26373aa1e5c540821a01515087968e83308878dc6d2f9642a1103c1f9b1790b408ab4b21e1a1d4b5fc1e546a4b27727c913f24111c1e113a9394c7564ae46e0223a4e1e5d562d3c589d46bb23101c6e2abad788730abc3c9543b65d47537db04f91b8689c5a079091658abc344eaace4e83a9e8715e8b1bf43d620e47048dc288a90353c0e075ebb0f670fe898713c6a31af6b09311048dd0e9e304445b4f0fece6451bd78db35a2403ef55268bd94f597579024cd4b8550aa7915fdd40e31c9e1)))))

private theorem closed2 : ClosedState 0 238 (0x200000000000000001000000000008404000000000000000000000000001, 0x140000000055d5048000000000000000000000000000) :=
(br 160
(br 154
(k 8 16 0x72090842107cad43a4dc14f82a5511f212392b051a3134f4269e97e0a7c722b1ac261c358ad2f2435a58750e8f64858f2ab1b80707cad4564d0984815108bcf4049e8dd1fa070b00d6a4d3b17d8439bd1b84562143a9a4083f3c2723a5a28f1bd185975721e6389aab2b478aab95581d1e63824f4095c9582cbc1da94941283e49a2b2f09813269e858bec1e39055159d928fc023907a3da6c40b2e99207c80c5f202476113d2e8ddce035b0067bc219362968704993564209936043a24cd30f1e0f75)
closed2_0)
(br 166
(br 148
(k 9 23 0x4628c7376ab0103a089a85aac5080875a41c45d488d76c52ecea61030e86ca99258c421c83396350661963092a69c110569014f03e2362968248a1841a83c1c461d264504858981dc0444b2da5f01c3b965b4b6022d004ec2ad193e9d840c17ab680904d273160b72c8a6907031b755a9d61110109182bb0b81c12c27605510043b391f2d4aa0f968e401808b41d8081caa22008ec825522afb68229081404269212ebe02b209a0446611fc85902ab3480684610ba5c4505758f15272453c9b25f02887e5aac16d01da526976301f0e355e87fc92722bda48a23cb6221e051b492110b21010a67910b6aec10b494ed4394902d5a055f2d2a4636d248438d56c8404744196844ea67ad42d750e85a011121176352d2c8d8c62d492d41e2cab4047e079caf81842f5499140a08b4924930eb27521f00469459086c14b6cd743183f69325c1fb49ccba875ad1d966e2d224964752496436062a5d4c2597d5d0c29e3e80cb2ba2b58c46eaf2008eca22c945c71e2103820bb8147e2e1f05ccdd424940f0454e0329ad42e07eacb5d44a0452e0e089a43c4aa75d079111997d5f8e8f18f0e352d249d42c5d1aa5cbe73361685a3a9b17d976691142d3c82ae984a70917c5a4919a6c2cc5392b)
closed2_1)
(br 162
(br 100
closed2_2
(br 154
(k 9 18 0x4b8ad0e2aa1cdd5e2ea042a532a855010a94cdc515685c024b974a92e8f4dd4ec6188dc02a75b07596891ea5c54bc06cbaa4e4508e48e111e821690bc544d5f85010c50e391705c0f91caab58785e348bcba7d3511a152f006aa3f8342a5f0e1e34a7c2a0f310aa2f0f8b1a23da70b42ad22fcb2dce40e9783a3f1a8685e8bab18d88380111cbc3d1a310f84a9606d3858158d358c48eb103c1c7e0782c6e4739450c61e2a55a4a4d1c86ff074705593071c80407af975c806808781d2e222a575434e238ce620fa281c2dbc192c85ce6e54b83c3e5f0743e4bdd12cf433d3f0f0217044b632469630217592286b6d8e55f02d93501214b27713aa85501259ad3e35ab1a2ad972586e47258446bba451e8aba916312c462588c5641ba12f25ce4e50cb78de45188f42c3534ba8d66f518f4d222ec4de3e7500f9b13a9bc5c1f1ea281d54239647a512f039bc1f0b2509)
(br 148
closed2_3
(br 150
(k 9 19 0x3259d264eaa6b41aa21f0011085caa223d4cae84a5308c062e2e80802151f85a2b0b9540ce6c9216b0f174b629bc44213c384eced61503abaa71cb5c7a1346a032d04455ace31ac687838fe00a943c4e8a1c87c0f3549c0787526aff1b1292d446107ac8ab0c87992360a20ed64e255d1582e968399c1f4a078217f0d8387c0f9742889b5f541cb24ea7110540e0f45310212d89436150b54edc69974447a996b4687873af09d52264b009c813078540ea2038e42a93a12e99c963f92988310f588ac3144804a6156b1cc062b0aeda3514dc1f6b826632f88456250d988a3620f8920d15d880e62ce8d0933427008244a2e03a8c4a01edc3c372283c0fda17e48a026dcdc9e560dc0f6e3d03c4a2b4598a1dac4507c6a880e17ec62454c86356d60785ff1aba4b0515a9d4281f603048c9642601f67e7302a84055d109384604a9929520fc0b521910938464a670fe827311ca584e1f80442b5188880246091775)
closed2_4))))
(br 154
closed2_5
(br 106
closed2_6
(br 148
(br 90
closed2_7
closed2_8)
(br 156
closed2_9
(br 150
closed2_10
(br 146
closed2_11
(br 140
closed2_12
(br 142
closed2_13
(br 138
closed2_14
closed2_15))))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, true), (172, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, true), (172, false), (170, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, true), (172, false), (170, false), (168, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2.result
