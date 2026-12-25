import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4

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
def choices : Nat := 0xedecebe5e3dcb4acaaa8a6a09c9888868482807f7e7c7b7a787672716f6e66613b37130d0b090705030100e9e7d1110f06e1ddd91b190cd31508e621ea1f0204df33dbcfe82d271d17230a0e292f2bd71425d5cbc73526dec3c11ce0e231c912da18e4281acd161e10bdc5d82e2c3f22d232d648ce2039c6b545bf3a94adb1c8248ca453bb413d2ad0b99938cc366d43d458b746b3624a964c4b305ca5bca2c273479fb23eae513c49be694e44ca67b06477834dbab68f6c9e5e5257605f929159507daf555a9334c0689081c4a35b9aa7b8ab544f6a75658e405da19b8a4287a96395978d569d7985706b8b7489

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000100100000008404000000000000000000000000001, 0x154110000055d5048000000000000000000000000000) :=
(br 98
(k 7 12 0x65f81064c7530acdce7231144601ba86e2e5fb710e27515aa9967515a2826851c4b1c942390946964029745ac69ca849dbe6f6302c8a093180d1e7c408a8b4191197ec451ceaa155bba83c0c09c5e52b981630eadd0b319134dce0940d2c0c9144106d0fbaf92225b74563e6276cf8f60939ad)
(br 96
(k 9 24 0x546e62ed03c165505e410504d05332281617c93ba924332991432269d61446257c1b9580dc4a31e819435c96c5b2af1b083d3b486f307f5c4dc060ff1d84561088668be70797cf65b93c81231568c942d9177d461a718145b0d2b8b4dc795f8cee594572545c4526a36d45b5aa2c4fce0f08b1e087cae34fd89cf207f96452660b864a322b089c23163de55025f8a459e31ff988c23c8cda9285fc914172a4101fe9ae35f104a3ed15841817194c5ae4a8caa860feb8b75426e0b66537b505a3c9e1b4a2b8f57e6f2283c37230dcde0fa3390aa5f4680c2da603fe032f8e724aa2a9b82819052285e2c0288c16222a9985efc051182cac2fc864050b9157f9237c15c6aa47059be9523410bf208914a50a02864370295da85571d9c59669405c0d4a59c5a64a4b7b95313c954fc94a31590dc9eaa1aea427190ae35f1ea55b4892aacd021297889094094dd4e10d174722eefaf96e0d598e45f70acc723d271b96e3709d02719d85e24721270b7c2e70b1c2e0d4f055be1713c36a4e12a8340bb317fa2fe929c60b1682462b9459c862e35ba189a8b5927754a828e35515c144f1baed0c0b01ca86e531897d64271cb242e1a4249a341a448341fd6fe94d020280ae35fa550c272da8dc6bf6486908699556e0b12215fa59f38c5e175d40a975a6ea7b04c486e15178278c81224942e7c3705894e32a869093e0d155ee2b85f8c1e434a139ec16490b85d2795cb213b8cb22fb4d752042907902052521a505e24c4230944e312c8281a0f39cbfb4a7b9591)
(br 92
(k 9 21 0x7492634b29301457db72c372896337f718b2a6be24afc4519138bc1e1392d9405078a6e427faa5660b254e24519608654283fcb953e08650c572d8afda0b304324e812507818450599ae4a65b3f81c192708a0fc9991925532df97eea53138bc457c0383cb22f917844552732868aa112999532bf0b653768197c1b6a09414454105cac1a5511ba8aeb379373241e5f95cca592283c940f05af8346f2ca7c79080c9e41706f193fd6606878e32781a2f5505078890c8805016cc45598640cb2426d054257095624050a9c6220593f681c719c70a87bebe32422649380ae35f210d9f00a7924d480b0f8f0a4334b8b0dd1e2f651e51e2719924cb826213854063129c3fd1894c0cc587fa01fe23518593cea222598928620624a0375e31d4ae5518a09b818c5862664a3a95caa6f1e422b510cc0b2bb1d05425d1740af72a81b59a0864451daf944aa8673c88ad3e060964e12a8949942b59310420603fe2adb859bc8abe059bcc4032b8fad)
(br 100
(k 8 18 0xaa64ba620ecc2aa531b4367c0b02c7a3747aa4460daf0946e661e82d1eb60183c6484039842c2927d554642e30c4619f03c66c95188f139842d541a424a3703b0b9f4a8f454bc1c606ae2f014c22f25014aeb50f2783484daca3081a31034853e4a3702cde0e7913cf2cb5a2d46488d1d46ad85214aa284212d1a7a552d51cdc2a6d3cab4e70b2b07c5d02aee445603f322217e41b2a8dc0a25e9025cb1f89439f09)
(br 154
(k 6 12 0x76171487f8d654980353a34dc0b8399496e484a117c2506d1a59153eda094849f6d5901118b2a3c2d478c437d904728f2f3721059b4be9209)
(br 150
(k 8 14 0x298348528994560a1da06291ba7d44be121145cbe3b21c1402d0ca6455f18945d406e184ac8a785148c47503a5a44564214994266157ebe1f57c682524032fb693e2b8c49eea27b28be6d390c53e375d03406870855e074f8dc591b86a181a7202d1c0d4b1c988d86d05884c2650d0421a1690abf1a032709e63221842c1d543157944599550c0d2f9c908ca299b462be0497c626e0a0a47fb4b0306d15042d3046e62032bb9)
(br 174
(k 8 17 0xc5022053eaa066d027fe58aa51e304681470c878172a06426f021114d05c892278caa950852a4a0685cdc140449476aa1293caea3210b08147890b81293aa95c2c540c28e5b6ba85918a3978890a85f2aa530289a42aa9440d26b7c220a6257022612508f9c096cd86068d06eaa5e0a264c2170280c943c86e47183c84de920a9741a2316405298880e7c4f8290a28159f00a0b0a8880c2a814a207028e9509)
(br 162
(k 8 16 0x14c13c5a3444a216044425f1685ba9bc00d0ffaa97444335fcb1c85a0a036d0ec0ecea52330755299c2572e82d122f4082884e32fb6ac86e5f2140b8369d1f6088335f668849cc31a0541a5f08b3d164e2e9546e59d50456cbc15240c44a6107552981289c4462aa1a1684e2281188bc14de2ec346e01a3155057522c1c84851540b15272e88705aa854058cd542a4e5d8d3682a9682a2527308583af86d02aaa5d2785dd42c0ee469974141a53124ae3cb846eba155f1080b2a8a2e81fb567ae49ce16f974df591cae57c5f1505d25112f9b8249847c44341130a9c3207c3459955be4e190692854555f0229b728e162e8ba6e154509)
(k 9 20 0x5c9443aacae416621fd1a4688a18fe19249270397e23130a03a4cca453aa985a62b20a76f121205a9ca631124c2bf2b8cc6202935d42983dc287890785b90cc4e4689dd40e06be06c5c3feda48257227ec0c03517103cea0ccf2c2758d0c20e170dce604330c82ef3410796c2746b28660c604a51aea22032b31583db613c688b8d79e6be29994c207ed04ff2183d02e2ed2dc0a1b45c6a88a2029552db60d9bd2e28d3a05e6ed430783b0ff86c278e41b18b893fd55463bf43c343c8288c32818c46c713ca084e1880d2e2315d92414b88e049feaa6e0b867d8dadf25baa306c113085aa96e5b8c5c43c03089548e31232515445539351aea13b2afdc986852f8c45f06c56b6312894811188626e0d712f8e6e564d323476616505c2fd7522c4f753283c44331d634a6a2194563263c61fc8fba76185b8888c5a4a5f8d02c46e30785ce30785dc418725057c6fb692422e51c8a1115866e5029140529dc853b9408664963a4c5e4f0291625430ae32e5657db427af836231887fd1485c162aa1c16dc1183cb8ca750ff4230c8c52e9aa20d85a9a2306c471a1ff8c5b7725b97c41db492195)))))))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000140000008404000000000000000000000000001, 0x155110000055d5048000000000000000000000000000) :=
(br 108
(k 7 15 0x76ca91c05cb4fe19b701d4a5112a0251cb05fb73225f4f818bb1fb4c05038103eccfe66b18a09dd87e3709a899e04e40b861053d9ccab0cf2472f92a0ce4a2e054b80a6750aecbb3e72c32397edc0b0786db25157d1895a77a80a252e84edc9fa30fc2d24cb269654a51917d)
(br 92
(k 8 16 0x8d1887618a087bf549a12340f769041f2932c58a752fe81817250c57d8a03436c88246944c501caa1843f528883420fce18be933e1ffde6ed4f8a2561daf6e523c4f26f5b12f80c173115fb8079749c05a9c9cc7dc322c7d4627a909ee199d5ef2a9f19030edf72e85c94767b9843e3ca252008142e672f9ea7b95497d0ec66271b9ec139ec2e05315d037170841c0d421e3d85d0afb225092a319103fa43c300b22434f819241eec7dc92006172921fb927d4a2917d6b)
(br 162
(k 7 16 0x5f17c2dce4fb96183fa1541b4761c2944820356e551b1d9050c0122be8832a06490b11f27858173e85ef5468fac46204a385924248084c8a034048a09e92cae938130b1909e627d0d82e7d0624a7d099c8585a8a0081c281603417b16626f506e62091546e86bb393056258a4cfe8e497d05)
(br 100
(k 9 19 0x347e13518dc7aae497c2029bf982657924ca7e090822dd9f503c26d94ba59080fb0586e0a2082513554b0143092a0a18d50b10b2684c417985b2097a948aaa131b106c178dadc262b211882dd20082ccc3f0093c62337482e140d87fea10fe839251b8720d1bd098a4856248ac2e4e06804de0b859702e130f0a62e0f1ba08614784c7e4a163218a030d098d904493b03c161ff904943282c12363b4345953451a0423ff5902ec472471f16c170c86c3c952483f1b27b099e2158e28c42c216cac41ff8f8c414bc428b432130b07910572a471b695b103ed642b2580213590bc7f0d80c146545194664b578ac0f1e1484d880fb0bd6562678146f9164ac0696623e02c64662d09ca40985916bc2b16c66d50b0ec36033f82d88173ca842c0a6225405761302a4fa80a0b2589651a1a8479cb27d8121309236390ba5c2c0b0087cba8b2b0afa02d1efa030042f039ca54474a805f6bc7d239de07328fac81799f35fde47c9642480c7962ca622480b4a9cd7ac42bec42c92017d14c4e29310192a3c9aa5b190ba1f56b)
(k 9 19 0x2901c4c06858141fdb111e3921a56348712a543213296714e722923c28f83f62540fb2392c109cfa86739f307f47d5e920dc26425104a16050fd99c391d894050fdbd6541442636109b91c0342636421fb39f3b9244c3297d01e2e33208d5f53a8b1f5b90cc257511f64feae7d614bfa0782d3b2b9d5041f94e156215bd42bed4781cec5363b78cc3b04dd4026f19fb8b8752e8b90eb1015d4ca8273838ac6441378ac965702856772e014ec87029750516bc05198340b8091db2050cd4407944a63f17198361424024843c1c0bb6404123650e0758808245fb727591194f2159f87e750502f91b9080f9953dd2a1d8b886660a3c9fc2605238a4121e0284fea4c0f2fed781f32a0290fa81293986557614af04867ea06cb813ae8147c8ef545b10142aa68250c0595517d3d41f329040ef5516b032442f945627f39751d88a098fc1691baac40b5bb09c8a32372254423e9224b58f30b2483fa7dd9a1)))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000100000008404000010000000000000000000001, 0x155110400055d5048004000000000000000000000000) :=
(br 146
(k 7 16 0x41648ce2261054e10d308ba6f099146e72091152e3c914e40ce91549e161322b6855894902cf802454c88c133d7bca992411e8dfe110b412291c80c199e504ba02059f4ab1819b1b4582720aac9394fb181cc222ba9490892973780cda109bc9a10d2d25973ea1a5)
(br 142
(k 7 14 0x962dd3d78cc0d4a529ee544b392100304c7e03c52c9c9ea55b447108e29510a9714ce108027a951488c683885b5e061121f5054131f854133d6d4a88462a214a24332da55b4627b63)
(br 140
(k 8 17 0x4b88d1d02c52180dea854a811048b41a0302d2e4ff59b8bb4248aca8159b3048e0365413d4e29553c490876c0b6a146880e16540b29d3f28908222168185beb2a435e09a148e08c84dc79846dc4637250842604c84dc110192e4ff0581455c4392a87fa092bd7e13a70185a7bf5953d0e4afed02c15714729dea37e516650fdb14532d215106c0615238028b46e156d110180b4923c0b38ba173a42daf03e43b12c282ca8064d84a2395448a8e4150680c12364211c5a8f1f9284c53099ec13095542a052988978292fcacc1c3701849e82a1b894142d5302c2e4cba99c7a09035191)
(br 144
(k 8 17 0xfc16890483f42e86c161a0963114012692c7ec2228a924267a199044e751642c0e1128be62fb01cdc2a0e23df32713511859c61488a42286cf8f44447c94d0acd098c2179d7356c6622a48b60e2bfd52cd199e4eac609444532f1e41c82651940e3722999e8209781c8a2209c0d78e215098f4a605104a665635105b22070fce95b04c8a250aa4cfb3b6823194dc261288c2ae27aed4482bc2c947fe07911740a2cb259a059855fecf0b9488c4318b3c46490c61a13188ff249b098b807e9df6d118f788808c255608b2c13680838228b3ef60c4bcf3218863115a90e522598f0394fe8f4a492039150e143f548b6255d854bc29c2a3d1a0e224cb458c13ec3f6316521)
(k 9 17 0x4b14b040760c0865038247fe67a799e4ca1e8c41a5520939443d5796fa88143985155e1e3a81d6a850ffa4fcb26bcc55a9e95e220f7106d365796c45920b4de2a530583c1c128b414f2457501cde9e458e41e1fd7ad42644933a9949b2a87e33e41a078508d3b6ebc26d042a3db70d88ccc3d18fa8c687039849b75299506d8a9698d1413945ead1af3ca4c5c3aa29369317331e4198b9e49ca44503fe1cbbf45262e3b9716ac687169156e2426e08f452611bde47a8d86e82448a812f5089e9982e97049e4fc150f48b1630cd8b56e7c2f0f3bb2f91122cb0b97ca80ff8f65c0e1ba3c21ed8629a1fe9780f3d058388b6b0a96045245207e84ca184524d14c99b14bc0f1a22a3d8c0198cb629189d8295b1707a76176887fac1192e2950fdd7fa91a51964928a33657b2cd120f0ca0fc14126e1fa24550d258af701cc20610c4fc88a0696c32c94822933e08a4c62e218514b6bf189649f09914b28513a54140713992452cbcd138600c22311ffbd8a812b0a2afc92110f91a5)))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000000100000008404000000400000000000000000001, 0x155110400055d5048004010000000000000000000000) :=
(br 162
(k 9 19 0xb9e437378b4040b94e24c25b09c4b361680e3f169ba6c04de138b4160113344b62e82d845a8a1046f94537872261bf207c87faaa0253514708e13645891ca3ba8ec9c333c9f8161148e3eea07cad81f4571b0af89aa715c0200b587e46780818015b0c8199116c3f34e0286f964bf1110540b228142a170d0177f0a82e04412e9c818962d00a452521c3e2ab64c999a6a10a8c8881100e580b026e2a94c0a01018320b038967e15454165a22268e13d92118901c0a259345fdefb25c312a1135051d7c1447e1fc382e329a8efada15251131fbf90e2d0e42d0fc8cc0f93fa0fc8fd6c6623c65f6d59314767d08864b3ea11fe5f0ac4a55423915c0a0287f4098c834b74e015ad0fb654a3ec0d0a8fc5a192084f05378360291112fb682085c7c634e27c8624fd36c2f1a49c6031ba54de378282c0cc696d3211450907903185bca21fd2c9b40111189241d8462492be29a5)
(br 72
(k 5 10 0xcd3583ece70a87e40c84534448354c46194a9c9597c4b49)
(br 90
(k 8 21 0x9c687d11a5c1e53271141b0a8153f23e87ef87d1f6041f904c2a64cc0c009fd1c25cb51c47750379844a6a3beb6a946d2683fd028130b928ec469a391e5be077485c3c1342914240c00205810350a6be84fb344ae237920472b633c502c0a05e2988018b4e49a0a0bd905c320c4067615ccc4f2e0a03c5c0a03c7220b4a699365c67193826c303ecc22e0791030e413e36cb688e4d01b1412fa3140a39473136695ac07e423774063ea10952b140ce39cafe46544ab69581322a945a3191290ac8e951b46d4feb5902a51591c5de221c7ef36d52ba8027d0959)
(br 78
(k 8 22 0x3b4683ed02035166e120a0f0b4fa130d88157d94e628d092270487f51a666e023095c1d828040dbc02c1ec245915d476b09fc7e09c660b611fba4fa3797fe52173f96c6c0283d840e6f220b4a416331394c79199f988c2971843c76415f0347007221996ce22ee45f43fd47248067d0040dd86b69a8d27c9243fd9107d85b8119afb680283f21fd27ca9c3783f2610487f4da0602827c808140e04925fa54a892048e4fa0fe85a3f1f5b40c03c59125806f1c760a6d2ec06a5065b493e7232a47d9)
(br 108
(k 9 25 0x4c7e1ba9904561c84c764161882150068db441446720b61856476413fc3fe8984713528b42a4171c32b0249f88c322d392685644277611db2411b895c52c65859143ff91447222b6cd088abb1194c27da222bd229a57a3d94711195ea65a298b4fd4a062440ca2414cb4e03391860ec169cb27257e60fc0a1fe8b4e272036013f4d5a8031b221bd285b05003531778bf826571900c199107e9e2d51fa25247f8c38d23ce00898570dba715080547f0e25220651d5e6cc8a95344423a44c3e3052281b58b63f1c5d419098ddac1fdaceb32130fe340c9201f8da6c887c0c6b04c0a72925380ebf643f2784c6eed3886404d66910ae1b5bc444029acdea59127cf18e391f381087194c834639ca9a94495297406af0b8089a230d80c2e44572a01fee25470c71b078951d964971d39c6b2a500437128ec1e0a0785b2e44e7208afeee36b0db4d07cb94724925837916181ab2192b80a0143833223f4d4700525910c84d91af52ec88e0d1f8454acb0b814abe87616c45263e9565b8c1f95f)
(k 8 20 0x8fd099d5c5340539218161c9381615a9291598e9709e1865010be40883e44a6247394c6caa27d8071694c4a45ac2bf44dde02b2aa48630b640a52397d244527f3b40ed9309149c613fd480ecb021d60512be3887e6132bf81c251d8d5039fc9dbfa168089811228ac9c93a930919da3243d36451bc88fed61488d6ed905b09b21308a72d6ca3f810157e34456c9127f1f8ca61498647f04c9f6290cc88f90e343790d12651fa70de3e229221fcc322931f1fc681a86041f53af848431f17f643814924c292e8ac19c8809394d1e65310ec86098a49a2262b5a040f5f59))))))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000000100000008404000000100000000000000000001, 0x155110400055d5048004010400000000000000000000) :=
(br 92
(k 7 16 0x144141618982420b7903642244341416b624414a29345064fb9082d7e5f054172eb60540960986fb2e42bf0599819bf994b67b6090a2a7ec517b863710629a09719ee458230645f4852a2e02e4f04c8b04be7d4690948c61880bddac18c14633e8981b92f8cb62e952286263128290c88a4daea2b)
(br 146
(k 6 13 0x520267d2aea27d1c3e2911205121950422104f2497532a358d2e72378853904a4817a4808ec225f8b455469e57ea13775639f25f184912466fbc6956d)
(br 108
(k 7 17 0xe298662d2f039fc7e3f3e4d80b7d08839e9441d9e9ad942988a1416859147c455172ba83b4232a97ec223f3e72e57b89fb07e48ae71ba2422db1eabc638149996edec05c4ce5223324a14de050e492c6931ec5a112498c5b1981fa493197a4c01751f1947e07199d54424a44fa5ba8f944895444fa0e0205011131ba5b29ef1832b2c4d447ae32b)
(br 142
(k 6 12 0xfb1e8988c3d11043c13d0817d1f310452abb1ea248438a3a552deaa17b0056508ccd2e8d63e301c5fb255ecfae309)
(k 9 19 0x52920520fda7d24763cf9848f83739068cd8c0498c54fe0d756287e2203f47a0d149323d0e6143d248441a269f3f04d149383484493d03abca31618ca222af1e9253e663a89a422881cea260cc9515fd1c9f1e9ac1f72abd324e8f2bea49f19aa454cf8ffe4c0b02c946263066a601fe3e520fc0ff1f188ffc1316856ee7cbc5316c223e0e3eba436c86b713bee09e9c59401298fc623fe40e4524c4e811f89a223ff02a1f949ddcf87d18845941f8fec229121dd9ec282285f143fa471b6121c5247617ef0c42d9781eed42452483ff098f0cc0a710481c8f523e1786252450fdde121fd7c28663d63114048fb048e92319148e7611651140fd80a395098a48f42a8144c7a371547a499f4a8c4ec8942d798a31318f45fd485ec05c0a6b24833358293492132f0cc3f5f9bbab1c880e50594c41207ed26c10f9f8c60fcc59ec2ffb6cc6220c74671119b92de40f98cec3f3da4825bd97a4c0e631718c4625751c44a099c47e25370be51e22095b116911f8556c53b6cfc27fcfcdb7fcf18e2d24492db242496fa0c3f79150ed8e4914b4694875631ecc7520698c9c5e60a34c66e1c83e3726beb282f364b3321003f69d240fcbc92937b3a82a249f9ec24bf63e2588492624290b4e4b46888b679093364a198c4dc1735927040b9b86e0a132f14c7e5d5f80453174022133088924ebf372fcb5d44993639f0ca43a7609ed1a4f8cc0ff118fb2647925958c294b3d244388ffc441b431e9f4335f8910b99afdd4ca3d6351e3)))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000000100000008404000040000000000000000000001, 0x155110400055d5048004010500000000000000000000) :=
(br 92
(k 7 15 0xd508afd1e52318fba2bf60a3ccc30856440c3701a988f1529b781261089f594090187861990882ef50949c2275150320629188443c890a8a411950785c584b9f00c1b130840a2a3112d660472414ba6e026ea0b36098793c0527b79b403c6c24ea4f0191e303108908a904d629609f4ac21052859174c5994da7dd9)
(br 72
(k 6 15 0xf1e8310d8282c1b2ba243f20bfebc07f9a26f16d99e86e1e2a91fe9909ebcca0590c9aea6601fe651e87ec6233cf0aa1b02cea7903ff2d4c9a3fd0b432310785a310cb54227b1606422b)
(br 64
(k 6 16 0x4c3391158bf0c85cba0c82822fe2b13015c64a07f64fb2a15b8c3cde0998c3e3315a28bab3158170040e2723c61ea3c26213e87cdfb26e3e802aab047e448e198ad14a19f1509)
(br 96
(k 8 16 0x689340ff1362c0c345aa0f971984cd1e198dc2e138b8d1c60622269bf942681fa6603f7165322c0fd30a381b8c7c1ea38452fc96c84621100c0a5b38d1a11213699866169157e426d14d7e2d054165122660ba44d6410507c4cbc22b688412561ffc7fc824330bc68446d9f5d1142e1115066025322a0814392651a112981908ac19c6b44561113e3e1102e111f91373297e5a6de3044da6290a644de38575)
(k 9 20 0x39fcea6881c7cc9329bf6410cf823220f1e994dfc60ec0f940a253e10e4a383a939040e8e1fb1224332caecb8c9415a44429f598f8e2210191f3f2e8f647645084c011191e33703f6db6182162f643fac3914fbe82703d5ed972bfe788f718f832de653f0fc4ca7c7e34cc540896daa1983fcd18d6da9e146f2391916330fcc95ea61bebc13a3b64422dabc5e2caf531144e8d3319017166f02c21331f08b087e02cdec2e30c9980bec9b1adb878508832044c29a66531f9f14617872d82c578fa154c5a3107044620c8cca62d711845a72070f43fd11981df44116a340e03998e4c231216503eaf531bdc60b33c502708ae8aa2a05174621685e88311685854840282ecc9f9d98b62802064f2429f41084542d0b3f0244505d042a5d0420a415719016640523989992a0b01fe40ff3907e87fa3e3f42917154c67a6e44b3679ca34113f74872914f807e8262d362e661358b224d9cadf1ba818cf578085a2bf6bd4c72b0854ae66298fa250948b07e8faa7a4d9029985a53af2f22cfe111985739238fe3f6da646623ca11c9ee2794ac28331101d7842a3d4b8c26a32655ee3a77d65066535d098fc4d1c82d043f15254950bd904c2a56e3756d)))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000040100000008404000000000000000000000000001, 0x155110400055d5048004150500000000000000000000) :=
(br 72
(k 7 15 0xead508b18aa6f4d8267d4490d4c05c7ab61fb29865271603e5349b0593f22a8a44a751922888de454483217f8a41f93926c2816859ce0819323362aa409856a40198cf45d92495b11f602cc407821880d767a2924ea82657d9559289537b0de2d2d9fc0b531742a0b26b181844da495f)
(br 96
(k 9 19 0x1b49b03e442014dd926f4fca24cc4944c58c28b9901b6a6d46d486e0f82eecde6d04c4b130a0340da26d00d76424904a0a378dd6c7bc62211c1666531368b5496f8cda491b51ed4c91bc29f80e5e2173337f93c92da5d862378b5c27d02eec7c4f9297b1ec99012306e2a829995c4e1315427aa0284c57d516b221321a176eec09aa8269b0ac8c48aa05005334584d6d326ff3fe32f069acc4c4a43211fb078cba1467eb3216f0283f30aaacd7e23b8cba0a1fab9b87a1e85c20c384c640c872a1c90c2c24132980a71e3029278507d6a8550829ed3df18856c033c984faa603260695432bf17e5508908a802156d19f638e2cda7eb33700215c95d01a533ff8580649952d4a60100d6a190b5f9696e308ff6aa39ce4dcae5d057500ce329b689ce336968090240104b09d70e34db421bc5a9b1789f8c1226c0416035d1364ff93875011799828d32d04a6d04e42f508bfe302ba82444337d5f)
(br 100
(k 8 17 0x2d2287faf124e69aa26990465e4f038f8a4320f8fdaa01a155b199781ea48467b681346b68392453c602c8a8e121b492330f816052f0c83242005b44219e30bc244433179f8493099939820984fe984225223217182cbc148f885c654f78083d21075b01242e9139b756d43ea345e164f02822276a81cda6ec90160e5a0255c9e076f3441a11450d1ef2703813d1534c85a99179f87e4f1e888081247e65aa4cb44bc9c0e034bd84090126e2d4717a98fcf106566bb058fcbc446f199246e1322809081121009243108812491f370f20ede1780c0e5a6de38517fa029847e0b03d3e8ffcc28e030a6d93)
(k 9 18 0xd1ef3f29d484d4717fc0fd718f802b08fd1c01e3014025bd223815c6665a8c9142d8080b228c8fc023a5742a0a9347d6d1c0542f2d7dd423a845e396d0db16e9108cd5209e26916d75e34907c5213e8b1c3d1396c32c70708a8e7190864c591462524e369f8e30a9558e0b1f5b750305505016a50fc60b22848721d5b63e27c807fa3e5e930fcad49fbc64704a16233f93c0a451741b9f84d86451b2482c042f039340b1b8545fd0720f9bb50c89e85d0aadba492ea1247f269246c042a12828cf8c0a8151c66068cc1f950b8cfc34f2d1dc6a6be33406c08cd34928efada0a8dc532d154b607f9e62cde05ca45529b6a542c039fc933302cbfd2e33c9149c1b1986e45058b7bd6c0b19312953ec99f80810bfa545a79174ae013cc59385279d508b15679080416b60ff31601059f85f9450c45d71949b54dd40c0d908410a82cb65d0c819251407cfd660fe9f484ae45829b87e195083fa7d9500c3f1903924225b6f0985))))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000040000100000008404000000000000000000000000001, 0x155510400055d5048004150500000000000000000000) :=
(br 77
(k 8 16 0x4d98b640c8fcdd362d550502b8c96cf30bc7460682e57052a8870c8282c44619e4524705c2abcc4ecc90bf422310c68c8508a6c8a4a0145cae0b23894fc54d600e028962cdc03452108848af0aa2a365dffc6227d2118a485304828256385416075e4583e411168647e0b9d80892818c44649150dc11189282909ae54d9046030b9571b68271522892a312969c61509446a11faa9b857f1268721d9ae2cdcc404bb51208a2ca6091c8fcec0d772a6d63)
(br 96
(k 8 15 0x1c7a21b8941aaa028332ea3129a216fc4157e154500a1922afc6c71aef963c3cf116efc45b0aa9b9c625018dc524513f73203c5c77a27186e531f61b5092788ec342b8c536d0146df1689544455019763ca108d1a0321214220347878558b42844dc242e814d6f63e85bb50b8ecfa0bc65e7a028a3330292439f1359b6798f07d6a9900924265fc6620c88ff2a85c0fec481819d52983c7fe6ea86143b789842f6abb95)
(br 108
(k 7 16 0x864c2493d8bca3248c71b29978576416c8aaf2d0c9b27f0a17a5c2a070540d3d85401851b29864128081c8d1dc6371115c0db4765c6230555cbc8a0164d11929ac368ecb7180be802067a1b817248f978020e7b95)
(k 9 20 0x199e43228d9e0d19b578cfe2a6f21ca60ada878870a8c8cdb32b0a13a344453068c44eaa0258b2729a251c3d2d96a542c3d0c47a2d47468c227e586619d10a69e0baf03eb76a25b8c440b0ca3ca65b1b9bd5484252384c0b48426c71111d162d538547abbd9b2028076a71816148422098998f0cad4a6719ec0b9382e7e065385210f0f542264b6052980a32062155e32272bc7dec85142d9840c1543242056c8fd79f457a35aa7187fcaad90655e7b1f00d42d957be9920ffafcfad9992103ec216c9ec281381b651dc6811137019051f9ec7c7a2bca63e509ec1fd1760feeda354e079f81c290ca8488716ad8c40f1e88d2e3727067325b089f88e02262850b816435ee90dde49cb60e3f91412807c199211e96c4d0f9e4b6873f8530848089521e2c3c4647c7bc70a1e82a330547c44088c986d4171838a7a894a846a3129462e718cfbbc4331895f524f90fe86ff01a5d81e258917ec735e0a8e444847cfa31470440aa3b8c5311c3657af7187f499310fc660d4c88908423d07ff2a313eb642e14131e8c40d8ec8f76e32125dc6155923ff3b0cc7e11176cc28282e190283c0d19929b2211684cfabb18a380a0d94ba4052aa5437ce02c640a171e8983f18ad4664218829b855216c8af424a0163129579ea05f6152decbc3d9380b61af0a10ac790ca8427e6a84f8c47113e8552d82e393d0495e1e85444c25b7b1ec661e98f19f484108fa6c8e084108549c3c7d169b0896dec2cbc4704c5a5b1f9120e4948c6e132544fcc5a6c6c47643318826099f46c271983422093785e30149))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000100000008404000000000000000000000000001, 0x555510400055d5049004150500000000000000000000) :=
(br 96
(br 138
(k 9 20 0x441e159041e04c8dad4241fa0fd8bfe3e85611e84766a2c1e9a22750310a121132a242b03cdc7fe4ca1409974310d1e650b8240d4dfa9ebd86530e18dc861704f18db49f1bd41f94901a8f1b03fce3a31b80ff1ba3d540304ea407f9c78663797c6e0f0307c86fca056c2d103345ec46ea8cc8ad1a9185aa271f806671601fa20630bdcc8f80f903f4d13d94a343e27c9a2a76a01afc9fd6190c5ff23eccd5a9aaf7e2a18509092470f0c51e821e44cec3b0083c3b5f09db806098ca368c03e41fe1f824f2d54c8f8223d23a36d4626eca3444f900cf60ff55007fb56cc1e8b5a81888032ac4b94df5195432260ffcdcf25f3b5d8363301f6f33d3c83209e8bdaed7e2e458dd27d437324ac131bf1a84161b8cbc6b74106f6689098bf93f05d189271926257ea32d38c8dd4e417c84c6e3d43c567b191556a8522bd65c9b2b9141ff3d8b82fc80997331fad40fd07c80fd62bd41f9850506413065544b81a848a467210e0a1737d1516370375064eb2602c5f94cad44e750641f2067b18fa948393706426aa2d4f6323323219e99275bf03c72932a324edb30fd8518aa6e2d24baa4cca8fb1f6d9347a248a516221d41fa3d04c2946192384b9491d4c7533d1004eaf5f11e8397a8f4cd26ca3a8ac450be4e47a0cb2ca84ff598df902a38250699b2914dc2b8f7d4b41b3d42ff03f6cd12228dc025208bd40276a39296655449d92a7b163f037d)
(k 7 16 0xdf1b9040b00aa81e22079552e0247ccaa941012529b428fc9c0482984161b915d4cc0cfa79984020064c66fa32da9c407d8882a8df040fb00c77e63be2c6627229524d9372be949c41919ad42fd117b004e208ad44fd60a6d08aa810bce4870a7a478e5264cad45285448ac35e8a6405aa178599265934331))
(br 144
(k 9 19 0x388847bb23aa247a620668b0fec81f6e289188ed8d25c2ff6d8cd1a53710ca4239149e8c51206092f88912071d8628976da844314b8361e1a02554626e79b043fd46ad4cd148884211313d00cd926868060d1bed2eaa37016c707c7c691e036c8611b46cc88c1f47a98151f1903c23228b41a0fa907fe376c80c64d96511045124cb256e1909c332e861ffda90832179e71e29d4d799417edda82237ec42871a17e9eb88551b8370d1ca18fc7c7a030883f29a19940662d6f61d4291f033d833458565242014fc3e328fcf42205864a4c41e808b46a8c49c6ba94d1fcb66102dac667101602078f1fb646b49934c47ded8a38b0526bdf4388fc240c9fdd4150d81e2ffb08657b90c329a531105fa1275184ea112cc1e0786d54ae2381015cf12720b41a7e110388a13b29981a111dc588a7522c8a7581297d21016767f00825a340227292d22ba866cabe06069f4e3b21bbbcea8903c05109bc7501295f328ca32c48b5f4c4092185f61fdb14727d3d034090310c0781d85b20614ebc34056c82c1e2211434160fe11682f2708b2c2f1b328a82a2307954dcd912fcf1246c091a09408a512052139221aab64340d3f07fa5a3e07fa89551f988460f113921124009f89aca32ec81e5d49b645d6c979b2ca009193855ef0282db35205a8f0addb2834ba8afa18825b272268cc163f1847e6f07978242fe8381922f29348d3365113d7b85)
(br 176
(k 6 13 0x7c7a45f50646e8b3d51462522558656393312a450f8c2db111cb0ca49a71850a47edb619c49a0c8dc8a6509cca878b1f88d78032950b8c248549)
(br 72
(k 8 17 0x75328b35b329c8b6e2fe310b7029c9356c5512a55b2461fedc22d9c6cc976a322201c0ff33c5f91fe7345fe334681f20fc99e0cce49a2ffaf05fa0fc88a3113ca948ea336cad70614390c83fd45278fe8519806151683426b602672894a988375405a184cc909ca9c46ea62e5b8f5ca37d92d4617c954df519beaa26189b89fd7987c1f891ea143d2a98ca9d8e50d8dcaa721507d0a3237fcd55532999aa537283fa0c8b63e06b7aa98be22da14a626a54f746bf65ec148cc7c07edaa3303f732625b37c9f1e1eb64dc31397547a2a0ca6466370a932cad50545f93287ca8e40c89c2c1e431e89bd91e131988ccb1a5f1fcaa650731604d9f6b37fd91149)
(br 100
(k 9 16 0x32805168f09a8b3d1cad91e18b29988f1c8f8c8078f154e4078d290dc5e0923c5f1a0185e4e46014131b3209f2178f8243faa603a3c2f1501824643705c7a458f4b9be97a90a63ec10902e9e0494d176e04925b26e5e0c85d12c11e83ca81237068993f03b544e26726c8f43706833de2b2684f1a5e128f41d2ebc1781c0609af0c4169149a3ddb0fea34138209fb1ded8ffc7c1908a4a03616a8662f17e49c077f07c24a465b34bfa18bc51a7a1f7100c4f905ccc0308829940945390df6e30c5c64f900617089984e359a1c9c71a7a0647c07a551203551e9c9480e26d489c2901e6d7a5da80e21bde859608ebc6e1b9b3e3e6092681c06856bc256c83444624f90fe8551130b64316d87d241a07fa0f5e96448240c5d9e85c1f2490c2417c8dc2e0549fdf71e8480e01a84dc2657db93e43fa065aa454d07c7ff7781ebcaf1e822533085cbc031884404a41918ad5941b97995252e540c89834098c87cc42f05d9aaf071e949c81e8b7287c198f9795e2fef0863e03610bc6f331e9f84f04a48f582336500e16651f807e5198a52a0ff118d85)
(k 9 15 0x7f8c5340fd0dc0e0fcad45a914dc2f947c69c82e378dfa21396d1fe173916c049e520391416839970f040bedde37272d92ad52d9c41c7e4f1e4951fa25343fa765af0f2170dc2e0a0b1e4ca2d22a08025505d19caec029cd78624aeb0a1b82a948c829aa8cd796c1c228c89c621eca80a6122c6b280ca6d789f90ff50a8d066548a52ea2204c89dd6fd8323fbb3896c3f139cb04271831a72521041629391fc520bb6c66547bb20a4541f42e3091ee8d08ba7e346a183fa1c6438b3f899c8520ff453b32a3e1bf43ff6182672625f02a198a7943fd06e1f98bd914ecde5106141e86e1f3fb8d3f18fe9b1f8cc3f054ce863594951c8dc1b1163fa719b2f18081fea9f640a0fb978cd94694ba889e60a8f85e33328881482411a795150720919b287aaa6e0fe8fe598f554ca0925d9af49))))))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000040010000008404010000000000000000000000001, 0x154111000055d5048000000000000000000000000000) :=
(br 92
(k 5 10 0xfe926a44e8d0488b37b5c22590924aae14cdad)
(br 150
(k 6 11 0x18607e825ae026140d75b5c7c4a1fd35c0b41a023f3a7204e02063ceb8016b8640e06313b358952c7907f4060f492620301a1)
(k 9 20 0xec2818340a633482b9bcec1b5a8b898347c2c83c0cc6cb2100696c0c840a9663251bc7a051082142818452c068f98f2dc448b9de47a4915c1a3a1e90d09ac151b835864b0171d818549c1a111dd70122a2d06884e79d0f40e89aaa8546389bb78cf97582eeb9d124428da13b0544251875bc2757d7284711a55c84de4a3183eb2a90ae7e09536b2f02e5722c9412426f1a232790c43b1613169bc1d10acc2803099fc77a41d359e6a41c06eb812051784c940f8bc140e096b37a788e10849bc325544dd60fe886ec05239e56e17c8272c033cad413ae04c7fd0be674f22ec740a07e81c12d65d9d81203d7890264775ce8091375b59bdae0988eb527179ba58d71d10d095801f79f9d61f28c4226b661264c22dcd8acb465b8a843b30adc99463303b3dd61e8421f5e9f98c4cc2248a4565a0b26f3f758d814669b5b0d263078b7bc3e678cef42923c9a98278d9548e265f5223844c606d4c2252493acccc20d8ccfe140986c7c01e681fa1544c1fd018fd484731198445a9b0b5847f0bd227836a65a86d6cc9079f8687924889427e3c81f6f10ad8dec207d4605395096b187e0d9bcbfa4943d04236313b0687a4f6f803078ed7b3aaa1ea849f6626164b65d1b188cc949c259faf40e24d0811b50c5e5c4d60746c2533ec6266550c5ac611f80de4bb2b2737011ac6b2f27835ac8f8566f129ac9ebb630882839635daac7a022632c92eed8a3e076b18c1a2d1e4ddc4042becc23e178ac2f17309ad8c2b11d76d)))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000040010000008404000100000000000000000000001, 0x154111400055d5048010000000000000000000000000) :=
(br 80
(k 8 19 0x3c80bceee92ddc7e15874b6c105f25136eb802d72900e3ca2e146ff33a4c6d42c683f49a294b0312c075618293795390a5b2141c52965103210a31a1236a157e26aac5267136147eb54b04af81d6ff2c6ff3144a754b53a89884e9b10e8d2e510432210ebad8e37e1f90ab635f9c9c6af6e0bc886bb1f97c1e45d351aea0a00fdc117189440ea749fab624c1faab18946fc0bec1faf146b05e4d796c60b64fd5f69)
(k 9 21 0x31556b58b2482457178780197cffb088bcbf9294b079249c8b0fc121e320886452d23c8eeab10eeb5cbe62af4bf4e1d85dae0c879bc6b81fb7e33112484c2877032f8ce6f3b8b8cc2a8ccf2ee13410298a755a86827e81f33a71011696ace98ae29143013573bb154e07c966572d624050a221fdeeb5d25b4052749c0109816a43b4f09e3fd9544c6215910947e4f0441b2221b883607d93d22552f84f9712443f90feb2f9c0ade2453b366f3892418a6e74066f26a1e49425f03ec4e599ac2150f381644552ea272cdc1e1ddc5268914a446485c1fa1b48a180ce34229107e9264fd9d38e5b681a6f2f91263bc97c89499293c14bb2f9083c27279e4322fa249e0db1eccf3ce2edbfa8115c2f1275d997c14bb079097f44d88674116fa187f427a7e4bf924483d74570be49e2a81fa319d1085fd432b0157a330dc5fd712a8e80a1d10d55275cc17883c5207afc0fd49aad8201f2751e674bfa07420ea6c044a492bf4697f583426ff19a5f03e57f429a1bc021d81d0c880041fa91cb24ceb68790104462861f83c629dcb6b1bfa2bb9c572e90845e406845660a6f250142e0d531593c0f17cebd18bf6a864195f8e9124314828ac1d02b79665f864745317ae9d245ae1e12c60040a4a0cd348b8d339bc45833774b4e94888480136998211be8ccefc335fcd8ee320c94cb606298642b04ad93c158755fe4fbf6b6351))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000040010000008404000400000000000000000000001, 0x154111400055d5048010100000000000000000000000) :=
(br 164
(k 7 16 0x5903fd0e8eab2f9dc420e2f0be6da9c848e5e926d075379b81fe877597cee912f6302f0e71168aaea377597c1407974364e06c7c22ee05192870d8e8a837e87ec0fd828baeebe0dfdcb17ed8712b3106869d65886cb08a3f47445dba45dd8c0185474de05590901c153339c0e1212b180c153b98c06e7274f)
(br 154
(k 6 15 0x3f94d9cb340d0eab2c806a20b2021d473b8841c5e0444e89f6cd11250100eab4ea59245e26da77a4c1d7124c6c00a74ee36911c97b183b599649c632e8888e0e9e38a44962109)
(br 96
(k 8 15 0x1fca6c78b1f3cc59b1107eea4d5ea2c5b4d8955ccc591b4980a0b9747fb3b894cd9e371646c548d8eae25f932711f21b014de0d928be2e2f9c999464e9dd265f2b9f8b25719ba82b0e3a098043a2bfc3e7247411640ff8ccb257751293978271d3b8fc7737844e25fc310c031283ae243ed1097c1f17d844d7061221cf39ea31dcbc1708848780225002dfd048883b04888cd044708974821b439323367808820921274f)
(k 9 18 0x27012d4c8fc87c503903874ed4ee2176085ad60fd04d326b02647fa6e2a895227e94e275e8a44fd26c6888845e9d4040fc800ba8ce75254b272794864009ac940e066026735aaba9663b0d8953c009acfc0e2bba9369f521947003975ac2eea3a25278714f458fc9b7500fba4a0384e07996daca74040700837baeea2061160d928dc451a030440756022597fe0ff954358aa06130bfa036e9ac1bb7279288a6c0487098949e0a334701c33a585c9e41130a802be522fe57a67cb15ddb4012b93cea459d5deaa6ee39dc3ab88b89e660ba6d567217a081709d1a44ee044045f164f3a83fc112ccae2d1f3689b3c88874b63301178831f07c44daea31c44669f5210946911d93c422a6f008d639198557c8e0badc42471bd0c724b0e1050e3a1f97d36024d887016d558885e6d332a42f6d77e907dd2290cef45b2c99a6726751797a2f0f0bdaa113a91cc16190a793a481d35818995ec682fb6b1c4963f0fdb748d04eae073a96d640d44298df321350d9eea260983bba6e1502f90a84c1fb05019280dee9c42a2e4122ccddc7c1b8543a12aa44cee3e222580c02a3fcba53d3074af9e7399854cf19b798ebf17a74baeebe538a41fa3fc2a2f91c7e0cdf0be47ffdd094b615592109))))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000040010000008414000000000000000000000000001, 0x154115400055d5048010500000000000000000000000) :=
(br 96
(k 8 17 0x530c84d0e304665f1d14c1946b708e665b0cef832775fadcec1fafc264fd143d9d081d47710341417502c3d36f8557c550db7d664f252dd121a0cefdaa0b9741ac20ba4465dcbf23f419a32fdaa6f2bd4842aa4a57a2a998af6a9a4e3a30d7c2a431967619198334637afcaf522b938e97e170cbb95eb82559eb819a38640c74138fc2eae2b96c06de051337c2e1d35d237e489986752ef160660671171d8864a421297e2171029ad2218285cbdb378de0347ec7542b3d7112d759c8bb9b9062fdb2c2b0a948222b8b045bfe3795c434603ba2c1a148b5cf257cf0f)
(br 78
(k 8 17 0x6b8dcb27903271bc2e7e0d03a7eee0790e94ba4664e067706e6b8e9bcee06321968e59a13f17e82cb887f3ba68a7b4411bc1eee2107f31621b7564910eb897ec0ce1a741f60620dbeee150e80ca695c7529032c9241a4e23a74fc7d9fe1e56566174182fd9d90e846f2ba39253a263783bae3f4e828861f1dca243a114e3f389462cdedb1fc7c8783473a4663f289b6866f9d248330302eb91a23c1a7492085a3166f6ba0c0c645f624829ed0314c061e0b925b603489b83e126760457536f0fe8ee6b904a636cf0a8cf2707e8b283e900a15129fcee9a664392c0e590fe0607289640a572729165244935dd20d055b11)
(k 9 17 0x870c8eb783c0a4e83c5e43a64330eea94c4b17e8c821cea2c1f0e036121cea02b094ea42040c5cbe5702938f916995a814ae671250667a903f2187ae0ac22483ff23acf5c0be52ffd81208ec74ae4e01abfd7078e8be0a0995ca6df5230bb8f88b040ba1b03171d069ac4a28465220330bb9424735958308b8695c2a06d4e3e15068e82799a9dd37e5302e66c207056031f1977d70360d2ebb894d605095661500c747f5f83e32efae6e02bae2987f5dc2633818a6e90ee571f1fcc29a52221e1850e198d05ed7d509a6406035dc7e0501b0a1c7cbf5384d6129116f51007e4647c0c7630afc32ee23923166e264a6a91f0f211258615488db4917a1ea4791995c92170be253b2485c220a0b9e42fc9e4a5820bb7efc9226029b7ae564e3b8fc4fb4eb5cb64c8fc3f60305d86d735cdd6b8ba180c8d771f02a1d3beb83f69d0f8291507ec061f3be18ee5b15a588a8817c0e26f233249382e055108bc3c15b2159)))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000040010000008404001000000000000000000000001, 0x154115400055d5058010500000000000000000000000) :=
(br 62
(k 8 13 0x775b8340fd8fd023a0e95744772fa0932315a88e7e252703a8e05758dc360d1303110a39f89c09faa3a13f13a48d11b85c9d5f1bc5a370d0dc9fb56c0fd80c0f908eb617d85f279a12f948082e372aa8c59149e44e3c85f2c05ae1e31d7c1e432acfc17c81feab21ea8aa5737b5cbeb64eb5efc5b0073a17c97dd4a4ac3a95cfd0a6114ca4f2005e43e4927014ac15bb814ae41bf4f)
(br 147
(k 7 11 0xde9b015f8038e250fdaa132ecbaa3bd11dd40a1a03414031884c1a023b4101a5d12df84b36d50041a051684a2dbf75112fc0a9b6b80373eb9ac0a2500de8f23beb8b25aea4e3780b7a098840677752b)
(k 9 21 0x18154c3f438be88343f2715fe174396cf163e782e54a4859b55b431100de702924b76a148ffe14968c2991424fb3f12414dcabc943750b50e591f8ea11558de3f9cf035a25a80a7fb2d112552eb880c1f6b3707467c9fb78a33780aaa5a6d1fcad9121d2900ff5a85a9222170ecdde84a533a80c0ff9b88713816d49a0fd10bc84a1743814053f1de45d664a6c4a4923baceeaa0689d6a7585ca60d13abed0fd371123f434586ff9394d0e61c975136b68713de9984aeb39ddca33700cc27712e88b68b2c888344ff87f24e36164ee491f9987e87170689c3f3089c1a599bba9161d138cd0e9bbd3133c4398724ae662d26c9b0285ca68729188cef436a2168beeb06c3837172b9f954531f84aeb2f8920537330b62d309b8b8080a0086898055f84a1a7655d121c73ac998a4ae1b95c14245c7441a26822d992ea0d8dedc238dbac6e2df048e7fd3f026b6d51f8ec5b0120aa9d6152fc38e81b1ba44cc331fb446475129447f7eee0bf23a59324ee3bb8ba9169b3f15cee029dc04773b550ec5a77d7129397861111384e6143998370d91d540de899f27eb606cbfc94db585cde5f1b9782ebf0ae1d5b5fac8016b0b8841709966035f393716cee196d0ee32055f964b5d42dcedbe0a1d15d6e210eaa85f2773243a55270ea3fdaa8748e771397eb8023321efc2d192d75536ba8152fc4804421d87084021d182d7890e9b8022f0ecddaad855750061c0c5f0eb790e9b044a209bbc7d564d11fe57f81ff6ab63bdfac8c95b5f98a03c13fbd2b1225e01152bd148ac057e2f6ff82f496b864563fcf07e614380d18a31b790f)))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000040010000008404000000000000000000000000001, 0x154115400055d5058011500000000000000000000000) :=
(br 104
(br 147
(k 7 13 0x21c7da2e9188013795c43223b2ab46f46d09885d4c2358848e1088802661df24343a85fc91d9d7a75439d6d0442a0d873f045263f178bb598a415111f8f822b25a3b8c42a0dd70b211770f27)
(k 9 20 0x6b83ade9b3686387e5a20bfe1fd27cda82f162f894cd6c5a97c42bf0fc842525a88536c21967ea8c41680fe8fda8956c0e8851f2c35619aacb50e84fbd645918a424a4e16a31a903f6baa0a7702a990568d222d87037f88ffd1f617caa819b4c2ada85a3255b02aada64af6e2a9050a39a3050b42dd5770e8c8b21104c1ffc14b41d0157f0217cb78dc7c171546c2aab6d0df520685c26daee7e1546e0a1d034871d0345aeedec2ce2bfc2ee91880d1b4d822c141ad542472cd48aa9110c39f88fb0bb08470fd4b3c6d12a1c37378973c771b3f0de251f611bd16373f9982f0a1698b39d206b78b4da9b2f0347ff01fe7f679696ea92d614da2f06c4c1ade9b0ab0a2f3706cfeb5185561ad14d8bc664ab6148fc66b56d866b553ac8b25e4e02214620221314111983fcae36c026d1f23c389b012bf4956425a844b352b608a9c8e2f10a14661d19154870641a87051f368da31771b55268da88462027e05f92f1f6b93de83a2d00ff0110acdd24ab52d425672db09e421b6c663e2103a3e0c46607e5079e57f8f8a75580b6cea859cfcab5a80200a75b4fd64648b45e591f1fb5d6a4f260691c0d239ffc6e0fc1a3e3a22c5ace590c45ff2c9397812cd8cc1ab617fc9c7e238fc4eb312b1c425a0203257108ce9327ce18fd590a5b3084acf4d9fb680e8c8fa14da04a9b6d3f428c4045e10804016d64ad8860d2713750132d0e88a1c17f4432ef06a1c7cda7e852a44a04c1a37128d8c4fd0a8701178128085fd7767368847710eab08aa256a8173c8447e3e5901270f))
(br 108
(k 9 20 0x75af85f3f5a9695615b0d56156b03e47916c822d8fc5c3b6f85cbfeb2195f670322f5b1f91cc326068ecde571284715378dc4a1fc5a3f19ceafad56444250fd7c5f28e1cae2f9bcafd2291296808a397d9c66f406a395c66794f03b4717ec2e2aa1c0aa65a5f0aa561b42894bef237822032fc39d400a1ff113383fd0eab28a18eb449e4e48e01aa86b3f372f9582aa18ad965d11288dd0a0d4d134560d3a85ca42e8941afe363acdad82397f24a071128aac5a292157d84470948f9e338a55659b528c2e08aac52c2072c9b85a2ab79e4a62cdbc6e470bad944372fb095a6c22c9444a2ab038df48082e1b63e85590ad1c441a070940aa25a9d42e03ec4a055b014b6028ac47a4b45513e4053f9ac47e92d3f0ac088a59d5c64794f13144193c9982e795977)
(br 116
(k 9 18 0xbe198b46279170a83b8b1d099bc07fbb814bc87f2310dccc9c45bc8cc835e84f262d473f0dc0eb60214acc15308e9dc5a0c51cf202ea1e4664e2d1f936029f0a1bc1f0e05d1dd20f3c9f82eef43ad8f27391d0b162385c3c9cd12d8b4330b4a6140f1b8ec2d0b614fce90da985ab68e02154551d9280ef2128b9386e0716ad8984e37199bddd9c0c80552fe333bcea5b0cc299c611f87e1f91844fd221005ae1f330ea3a331a0f99e0c212d95c021df166703f3c67537917fc670ae2d36ea4e1d47c758d1901fa2d81fe024f054b69b0cbac2948885b3a81c74421023a0733d361b0126d3c31338fc5aebd20ca3400b787d9c01339bf14cf17d81ccc4de2ada3a88ea42b06a4a619e1ccc5ae902621008ad36ea3381d36d5251fd3c0b84ca6010e8380f2601e2c7eea3f95c7e1567094ead11d61c7de42b1690e3a77174361701e90eb363ac3999386727c3b540e973b80eab188ba6c4e0380ff4d84404071321c4e9b168ba5fa544159080ac5c052db63e21c7ea4470f8ccc1012702a425301c36030a008660127670847501515b59)
(k 8 13 0x1684cea1684c9c0983fd8a173c9d56c2d3a8740bab8144c2509b057ed609ba4f233010b4270ac2e5a3e875b099010b9687419c024e4a751351430ac9e07116021693fa0bd20399ccc168081dd4426200a1c01d6a4e2d43028988462a60295c4a0eb78173f804ea4e04cec2e01a97907d6c3a9889d7e667e3c85c020c45602212d01442bf0147f029dafc9c2742afcfc293aba4010db5cdf23b5fa88966f028856c94012fd44bf169fc9c333f1fc2b2d1fad9b86703fc422b17378a8315f8387c56144ad0a077509f945bf8fc4b5092b38ae073fafc6205a91311))))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000410000008404000000000000000000000000001, 0x154511000055d5048000000000000000000000000000) :=
(br 108
(k 9 19 0x5b0e834c2a90341d12b8a8d9a8638a466c03feacc2110fe5361a646a46330c5a1534812586a9b6a269ad9a12b091e13259a59aa307f8fa37e836a4069752ce2a356a45fd3a361a56c113f2a5565a09722d111289344d34844d55600d17e41f3568f5b0b6a45b531fce789612b8a466c2ddc4979a35b5bd15aa315afa714307b7d3480c031130a3a8c6c72b5010a47468a5ab43f9aab8e23a3751898261d05bca0fdf8ac8381a169480f9628ae1dcf16c6c6603e43f63495c0f9238a40fd0a4292d511861535f5ae3905c3f2398c521fa44c6a2577d7295a51cd810ae2fd3d924c6248c27b31f7c2a3434a15f5226a184f6abe553a346a0fd9a467c883e4a22ff0c76f9a0b4c78ad709e1b880fd81fbc54b569240ff41f97297fbe151a7590ca2ab07e135101f2855f7d4d2b736ecbc0b40c91eb3cde80e2d30b2c79248b5c404269e01fa6bf106fd8369e4b24e680127aa46a230ae28e034266b596c80f0c27f41f90ebc51db29a07d8e22303a5700a6d48d4d11a40fd11e5bf1ab07db34a21103b00a6c28d51c17c67ca0fdf8ac86bb296faad65)
(br 146
(k 0 0 0x0)
(br 96
(k 9 16 0x21598bc8e726f82509a8c043a72436b01b6b0110d08010e87beb5c218136f7580cee3707b5c880d809dc3df5ae9a1bd362d611360f910cf7ea44e974064dd4a384e3c0cc370a21470765516a3c883fd8e4d9be7d7983c5575adc1e768e2e9e4aa3b91134668f34a880d2e8cd1c3a2f9bd0de3e8ec36030a06c825d4d8083e45ae5e04d2e0f10c881a76411775c132f4f7120d022152306e22cd7420ca3ca17eb490875f479818853b865f88ebf91ac0316009dcf2060fe442136f92d08850770b42e20302b7b5c240f0a983010e93f34120eb8869010487544a1798061e4f03d341b04e02aa9b37c4c9b6bae8eb4701afca2190f0e8ddc45fc1b946a0ccd2bf831abe8490b28bac30e9359a371cac33c8d4f60243850ba551880836311ed7e3a46fa1d86a7901048325b019a4022d7d0820ff3ceb9be0d0ea8c2d519d88e0fea7996a106482bf710f652193)
(br 80
(br 87
(k 7 13 0x1bb970542311c9c48d5396c3f89ccca75b473d926313da481f4dfa2fb93268c4d4844f0f7264d2483f5ca311ca07e8c69c068981c76313506b264d728c43df4735a1aa348d210884825ab7c49a9323988ad3524c93215698b6df412e50d4964d3951a5fa68217d1b18a382446143f807ed2df502714d471f49a31ad51)
(k 9 19 0x21d2fc49a311ece243a6924855a2707e3119a3c68d2e5c107d789087ec4d10da89a692d89c4222c1569a9e24d138fa4d3f0c4313f11851a4133485fe31712681d5a91ca61fd9a55a967e3485fa2d1a536a4168c51d5a1d871a462349fc427b18ad53618d6821354684336e3e31e0b7c49a08e6a627f0a2386b419a4b457348b4fc83874d51bd0a6f6210841aa583ea51e313f2b5528f5b1681b35238490b8d9f80677332715a36318509d4e62c280c493c8cc6a312171931a403068c6a45b8f1349c693d8c4845a8fec9101fbe24d473c48471313500d06477298e18909bcbf1d11c4201dd8986889d026b22ee9aa209d45ca678351667cdde0862533c442f606d1c421d5b2fd163517e8e215aa69397e7f51850d27b558c69c7b72c28ee310071669274dad11c473fd4a3c1abdc28b401108ec3a23cd5dc2e4f260e108424b07f07ee08260d0933f478346da63fbad06e6917d90be9a8071a0012bf9a45963fbad108ba07f24a0dad10a5c2868ab5345f603a1c526917e89adb1dc855a9630da46ead1081a89ca09c3457d9ecfcd43b885455a7d033322dca3b84e1407439a47706e26d652833504f0c0622121ad9722130d4d2111a4cc4e9a02d43a38fd5b22d7bb0b47b8526d0e17fa892226e37a139ecd2109ec0a49d79315a51508442722d7094f))
(br 90
(k 7 13 0x42366be54b1af6c1fb1dfe4d06ab41fd6d9485489c27854d710fae90f1bfe45ae228d0022129ef4334786619d1348279110a8754258b1a00e8fd226b4c18180081d34d2ad002978afa29ab02fd734be8e450a0ca43485f61fea680f4d5388a0df42b9781c5269c51cc8807678fc9e9a244a42401314700bec25f4626ff4183f239ad35)
(br 84
(k 9 20 0xc5419363732a0f741d6184b2dc4070bc0e3fd2989a2924eb80423388443b9bc0b2846d2fa0341c02654d84c651784fc4e42d9dcbc6b3b8341c311f9844202496111383566ee170122177068387d048e8855c7f01c9c062c3c7114925bd36183e2fa0914885a6447f37934ca050ca9ff212140a09109f8e20902465851104492048bd36afd3481c7f62603c1205131f884dcb50bf42109b88221204885a63c6f3e974460123ade3fb17484342440445aa064ca22029975534c51c13ff1661025d10133418482fd0fec2fb0fc26830907f64f248875c721fb12c8309850d5091fdb480ed54198d681a506afb2db451e4d4281c5f65e88c25e2c57d02fb07e5aeca92185a41252012a11fdaac43e643013478d9ec0401c122fd07ea687b1fdb4995f6b48f0986e3b430361a8f1a47f62123c76ae237d4793)
(k 9 19 0x8e2114b142131cd005f347388c64dca04924062a40c5a2100d4c17c6b07545691c25371e52108127b0040a098045a3f0040a96f68e2104e2f0beec846609497d469c64da4690c9366526c65a77149018a4a1458cc3ce340c07283468fe7cc843af6658847b06fe6424965004060e364680ccc9ae2036e2021d15c84d610c89f52c36eec11f99489b0722128e220ca4f7124a38968d1484f1d88734d69d4880db88093c16994ae96429111178c51c92f693b523400a35ec07e253bea4c5246934069314d6926ac11074261e3cd69940955d5a231543179169846602fa831f5e691004322119e68f23302802420d16b888a39364dc8ab48e7d3cd4e139854e8b2d8dc5a2393e4dbd72f1364dc891f6d4f7ae22393d4e0b4665e8b0f36e2d568093802ab5b93005fe62dfb71499f69d06ab07bf31113e425169064f97d18a3826ab40d6b2a495a7101c5bcf09f9e54d0ff29103b8d58022f1c4cc03b942217fa5a4c0203b96b5f7144da9ccaab7156a4ec848ab7df6cf723b5506f6086ac1ec42035a0723bec9934a4770084d0609ca68f1314c34253fad1dd063bea96c5b3f3715cf67713e5b6ca008940137898b64fd80e3dbb804ae1f2222d70985)))))))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000000050000008404000000000000000000000000001, 0x154515000055d5048000000000000000000000000000) :=
(br 82
(k 9 22 0x2d610ca94119c9a9171a590b41a3c5246c61a491c1266048e481008e46ac349d901e7246bc596bb090c34e4083ce40fc8e70d244959f31f12c8e1046e0d0ab640212c52591cec208dc248f668636a94121c9dd24090a9dc8c1c8d42a149242a5fb1f21ec8fec79a747c30903b63930db207d8e49fa3e92475287f42551879138ecae1e5d29522a31b010282ae39db6474352c92437cb1c4ba6977734c4a6d894da361a519d60d0d80a5ccf770ea18bfd6c80225118682f0392a4446ee6609926a310f8be24735529580908d24c39ed50eec27f3700f130a87fa4995c24526a4e12412026620c5a8e47d825646c86ec72ff43a0206c04ae1e008947e3cbbf69a885a70c91c6a9259c53683ec3fb7d02feb14e92881d0eb28ed9035b54a860fe9240d1b8fc2a41090d401436983fa2490c26258106ad94307f714e4350268e2f06d2496c51d529b4120d03beb58009a4764fcf0a8aca41f906b297d6d528520bf4561f498a4610ff49a1f49b44070bf5a20d2687d2629dd07d945f44b3eb59a8da396981bc33693f41fc9dc4fd0ebe8721c8ec6da67d6b074822a920143a0712644496b6d52acd587948bc4f1833c5060fb7d08e390e72d872262bc50702d6639fc4e510cbb88eea358343a0741ad672ed01eae32df8cc1a2f0bc4a0d07dbea48511f84a7924b2a3ac8028a21563894d6ee5d03edf4d41f946d29882fd3e9ad0e07e4b24918ad66b9e0494725016c998ac0c9acfa3ec2a4809c563e028eb24692e944103892ee2b06e913590c310ff4ed1c56026a0fb004b24923b7ec35238ee86d981a1)
(br 184
(k 6 10 0x179941e017b3698aa2164c5ae210f6d6216cc8b352c189bcf2292b83f0684c85f4d48e6d2b)
(br 188
(k 8 14 0x32dba415192ca503f3547248becf663029d03ec15909443b1793c0e9a92cb310ab8bcaccb09c845a7b9314462aba55930c9e3b490351f5c47002d966a892e0f6c9ec853a9618d286f109aa155693225dbb59a1492401351790876876cd2e2935238099ec7f2331f14a5ce83c80a686a0fb1098832791083a312880f791484c139d10854d4ecac49018ac10c8a597ac528a75466a6ba57d)
(br 176
(k 9 18 0xd335019d45e4e3d876d3e7036f643db094190e899a8977b6b89f600a8c01178d89a5c982661057356c9280cb24e06d46020569b64060d92bd8483a2d0280bae233b87909b1cedb2d711a8cd4593d804c10316b5e0c35ab2b00c02804d27b03091ecee5693330024b4d148e529046013c43fbb64b91090252411f4f833a668fe076c8969f5ca7048ed2467eb6478afe9c920913e61507234a0ec024b1d15836ac03a0d4a12ab2481f835599a9da407f6560704ad8b492691ae76a525894d31e6b8ccf2496500c9c2714836156bad81d069d82926156409a1c9c1a48838921f84a940e330680e0da30e88c046503fbdda5094274c2b84ced46012ac8cacd484350486c0ad7025640612c2644350180fd5914b34008d81bee91019db7a23090d4119dcd42904ecfb9584b2b01b35228e004ee234bfb809038fc8e3723764fb36c3e1bfc3a0d119a84a235921cd2073a5580c7ba6b9407a60080c4a36148040612c79984235488a86a574aa22ec5ee54d0964e131a84874071ad2b590a8355802076a8027975350019113ec42a279194fd645e3c8013513edca59910bf5c43e2cd0ee0103ee141fb41b1423c2e6bd8962fd97a652388c2c95cfc32f26a23819af561ab5c8e62b0506cd27dbd9592421288028f12a44423063e0c4e51a71452dae5918a5675038cc9a126f5a2c519a0dbf29107677008afdc426b5135a531)
(k 9 17 0x6a348ac0db22509238693293c560625553b86c8dacced031b849dca32148e06253ba58430189424ef3aa2529744a421fcb632a1c149e06251a6762ffbb88727829688676818954a325660a77024de05442b27f43ca1c4a4f03dd2a8aa1b3da942b4fea5aac85642b0acf20a0eea26b96c302b3551439e45a7b1785f9d8bd46952c2b0bd02968e621dc762d210bf6250952a480101b8681d918609834020fbb851ed76b206518050c240037606356bc081f921b2c0107c0647dc080787762180f5c2401b6e0442ab00a1d3ac08842565441ac045e1459ad6860f6ba3988ae410e884d9518f84251b5cd79e34b65462ab2c42013b358d8182103076231f10e7861292da5cd96ddf8d46c3457009ae010048c34ce74010790c015135b5e9442964d241e290aac2f0ec9e429d04eb9ef86920080ffa8e384207518050c008e9044e7b0383fac1906a2fd80e0c24d907909bcd6262d06a33a507805dc218840207090ecdf0a0247cd5561a00cecde7b0d4f6d6d73101a125586b008184a885ef13106f96a80c12a34a3d8063128d283c120121594b91)))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000040000010000008404400000000000000000000000001, 0x154515400055d5048000000000000000000000000000) :=
(br 164
(k 7 15 0x1023b513d9aa141193c1a173d9a9e4840d638dc2e81050d4ea791e48457054b0d4b2cd3d92c0366af4151c0144279cb17f694036fc4ec7770281a77154f0541e8ec6529ca853d8852c3e638158c813798d1cbc11d9ac121a0c1c840a31a94e2213b97be8a57503fcf24f1c41aabe4f74a2b964aa6fbd7749)
(br 192
(k 8 18 0xd45ab23ca3884472c8751384fe287029c45ffbc9aaadaca3c7011bcc20704e6a031bdd37a07074a66179012b88435770f0dc267709c6e9b439fca2053884d639aa3cd64130bc8086a79238741cec2d14428ac91c26d62c805bc6f192b807510fbb9a978ae6f3b9ace206467e25ef60ec0ecb814023145fad66a755133ad6945908a940e2397847792b9642c9a838be0428ab828712187f26a020a687c9c7e6b1d3510df83a0f0f8fcea2f19075e5dc11d44511f884df6b22d00e792bc0b5882c90f3271c355285a0b46022188fc804d4423725d8e00878845aae3f906a3a4302d191c6fb3b7d)
(k 9 24 0xeb1b87645abbe82b9f9354e51459fc1a27074f2bafa6f770e44cd406591e41a629246afa8e18474c63185c6b8e3e9e45a6e210fc6e1a84556596b1850f4651e3c082d08a38fe830d1470b8789f2a71ba0cfc4e6a083351f169f8452403ab3a45a7924acb38d627338443f170b2ce6338bc8ce4d389e7a44133104471ab39c414353189c0f16aba4de808f27d22c7932442532e885716099c9e2df4688111d008bfdc466b26a15d9a21379ddc5ec1383cde59353da381d009c8027767550712419633388413e59c074d002e2c60295cde6703c4cd10781ddc64433e936e267270b3e2996287decd4996a884324731952de0148e6300be83a0135f5e48b61c27168de325104c02c6288744eceaa004d6c6075f4c6d51f565069a07a0d4e472cb545ace7e5e1f87e5e518387e7f0cc2e5e075906492009dd9cb4019246a16b8a056628c47e6b301e3808460e2be40e0319d65dcdc4912461811a80cdba866bf3c82a434719c42209ac6a214da1a48866b10c013bb5de9d53a3b8046f00926f4eae2c69e09b0107f4ef426a27c80ff79906ce3ca8c024251001639df1506213566944dc628671d00a8c2ff182671d00d3a69a87be8020501534ee00a6c1eae07a6c02053c81e4173f989f366c633e48627c81e0ba852e4fb05ecc05a9636f078e59e4337d35a7f58c198d60a2fdee6bbd1fccdf4d4ea4f510d62e658158ed4a76759a5)))

private theorem closed0_18 : ClosedState 0 238 (0x200000040000000040000010000008404000000000000000000000000001, 0x154515400055d5048400000000000000000000000000) :=
(br 202
(k 8 17 0x1b032496d04a16ec09c316413960db66acc515c2449136ad8ad60570f352c8fa387e190a49356a56cb6807c5539b615f401f14126a470d576d66f6c87f46d0dcba57470481fc9b825f5b286039644f00b1db4a56f0480123519acdc36a3a14521e061c8255613e48e396300d4d52b1875861ffd0c12d60a8a7357101436370906ae21b84ac807a69a83b8645f71612009dd8c09591cfb8004dcd66a6371470cff0bfcea63716d0026e86fa07946711183df407528240927a1b58189b17c8022f3e9f93603389d68e9e0026ff52964dc2475b5a5d0eec28c82da030387df47d09d951)
(br 112
(k 8 17 0x3cc37a16c8d2479d00137a12b9164711c266e0dbb001a13737fa88a2f3144dcf6b24180093864c2078d04d9d4e1f517988e154583b6348ea2d396a11456434a2c715da8f1d470f24c702a1406c589c0d298047ccea54280ab2a26e06182b2a50dc27e8ff257047fe48a582feb269514e8f9abe8f2172b81b069048c76ee2845fb771311c0ea3b381a570ba881827e84cee118591d2085cf6ee571f357d15cb20983684852887cfe061a81f1b9a8dbe808782befc5a4472b9dc3c05009dc6e4c8a5cad23b878038d1f5163)
(br 212
(k 8 15 0x2d8980c0449776301f8d7881861f105be78692a53e8d213aa4a90c91e1983491480f271245a03a9591f0d2348fc3eb2614180c68151d9c9d0287c00a38e47e0f035280204d34e22319ba847414b9f8021ec63adad2e050d81e690fe8369b2c90c1da682a3a7b65440d8bc1e6b5583f02a3818c71b208bfa4680c5273e60696b01018551d561d9ca1b3a940fac87faab1480e80c0ae28e8514b65342ff03a076b1ca1a95444710c9fe178cc86038654a4ff1bf474ba528fddc153582843010e81e7ea5517d6d)
(k 9 19 0xee10407e9ab64365efa3ea949230a95574e248b70d1a054746e01ce5a41c9781dbc07075f45249ab314610ca484fd1f84ce47c1ff984c28c2acf1c8e84f141d297d0f3515ca62d1f8fa1e4f174491dab16d4a06da2783e491d590ecd61f2480c130a9d6150dcd6fa1e070261e233b0fa1e823a4f476703501b588c743534bb806de3880183dc452cecd1d3909a1f1680f64d23f06413372c9a4099a49fad907026d33b854dceca12b8ee6b070f351acd9a50187f40a80c773ab647e2e3a2b83575b5f40c85cd2219f79d86eec60e45701be90401b89541c749e8ea20786cc23ff8cc7d0b4c23e03127cc139a9b4061e2380cb635b50fa8b35429bc3512542ee47284726e0e4d692470d1f11c0c6913a94018e88df401e59b9dc3c1fb6ac8d8ae6f2da0c8d619bc34bba8c1a6b8a0680d1cb2664184135b49bcd4a10d237169b5ad1c0d1a87f4238d43fed17d1ac1255fa5e8e83591f01a18d641127cc1e348b50c8b07a9c1f35368d94e9a67acd5b380f030460f714ee5aad4a0b9a586c61b4068ea5430030fca387f43fd98a17c9354a03fe9d17019a7647e3616c8e7fb29cb2473706e2f4a8652964c720a399bea8806fccd6ce9228e583fa47017cb15adb220f9b3a182e230263756c739047513fdbcc5d06b380f20b8a947e6b19de48b78ec8d846c7209981e41f70d26b23b3a1beafec043199dac1b34b4df40c9a59c6c8fcb5b4f616db426671fd287ea5294ce2fd91c86d6368d45cdeb20d4b2cea503f4e29d9ab319782d23aac6d23acb3a940de49a4018db1c5b01b1d44d66e3896be98c04289b48f96634f05))))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000040000010000008404000000000000000000000000001, 0x400000000154515400055d5048400000000000000000000000000) :=
(br 90
(br 144
(k 8 16 0x19bc6a26b3cae153f06a5701a68119ab5c5474d66f0726c17219b81a87fcaa869b4115487413300c42361f9fc066319e8b1c0443338430d80875f400909b854ec63e78cd361b050821a1b1d80241638821bce20f58553cc7008841e0775c1e1a155ac761d108c6c7208f82e010f00f5cdc216901b90d09a48c2e08c06ea17d7150906a3f00d9c049d408386e40a1a6caa1563ba8c96b208d61e69090226304b88af427d029a6439d3b13)
(br 112
(k 9 17 0x1f40cbbbde5c971de38631be74c1711966577731fb83207d34cc11430300c0a712796db215cef7a236c8f8a835333e90cc603006a96c98f4e2e775c0b9de5c0203466151d009dc8c771de390e130a80e074609fa0341638ef2e9613d4aee0501c0c033b9862a0e814d6075d640bd189f63b1083a0510cb8320531ddc02171758e0d198057e463e038460113ecee21f72940d64e50652e05199357e3e3e80d649fa07fe33770298c46028180607118aeb9b8423b8c801108d8b87f909886fc3b0bb5cfa13150f3dc0fcbdcef91f2c8ea4d2c99c0cd907855461fd6b84d72ac8d43e1385c3fee297d35c3e03636928450d1818ee156780d64860640a2130819b20b8649f6810840c7cdc5087f4ae010640c3c9d22d7a17118aed909c5c033a6103354c2871f691a54238a8432bf069ba94690b87b1c68112b8eac6038109863136f414775d0cb050d83faa1c93b83c4e2c439fc7ebd13ed3a03050bc6e26b204f1aa703318bb258189a631a8a582cb7d6c93eda4c9014b60dd6c9f6b29d078fa6369016b)
(k 9 20 0x14a690f82213e45f23fe92ec707a05ae6f90446e76ab3534c023b0f83fca56db1556694329440a699cd50e0f0381e0743b7868b435a1b5c4fb16a7556da06c19cf198e8159a07f59a5203c036f67364dacd2981109c85b2b978ee020b85426233b95d8a458083e947fcd02a7709804770700e577100a1c3cd427c8a406c38fc4f9670d695b5ac40aecbcb3a70bca4a71ddb41f4a6ce68263f3480a1bfc0534bb1487e294d6d668ea15a56b27d89fa369a46a077009ab641fada13558b71674558062c5a690fb14840d8083cd20cd281be8066901e35b600d3c22393e828ae171336c3ff46a0405ca438cfd468ee27608fdac026a3b8fe8703be802770bfc0a4f03f582064fb4d1ac463337804ea7721c7e2e1f93c0a02cb8c56902cea0433170056c0d9c031790806052fd2c09a0fdc50fec7713efdc148bedadf4d4ea01a7d2ac85330afdd440829dc5fc09a4667e1041b030e099de94bc06b58770aeb9bd3641bf03ff770a80c030537998e221694f29426770f1369d053482fea096d4a05519985b4d4da960435979842e5b1b0163)))
(br 82
(k 9 16 0x63552817eb6c0a061f6d00fa10e8f803528790e1422120083d8e10c74ec47dcb8daa534a09166f348984bada95b41e1b46d42436f0d0748252ad435ac011f89e013796c0f5296cbfa1a22279bdb26c87e776cafedb4265a920a45faed14a27c93f4522da940ca5f16d18f9e5a1aa1d8a090249fa0329c1d09f28779fa608779069fc4e3f91d2ba8c6c3df40f0393cba16815bd4ab22c8b6892b9840c1a2d0b2268d368340a169641e6d03b537c1e77eb9dd6a103afa053b20e985a6d0ffe5d0ea0a18cd1c050980497c70a88d1c80c523a4f098920314808792e71079f40d2d91807f101bb9162f0516d4a0304a2c04dc249dd84b64b1fa95bc0302a036b5b05464010e43c17855ad6c32a507e1ff68aacbafa926185eb601d288d3f52e593e5b40da5ce41251be812d6151e6c33ea48e452175b2fa32a56d1e2ee231788b0704b581b7d2088d8e087b6fa096b01370e413077985c038522fdb5be925dc24bbab857248dad4043cd40f6990c038043c2e6f218244c33c3f90f1d030286fb32486091303ce7c90fe40ac7031b086020505cd623308184d041f43c740a41150240a1ac0c1fdcb2d412070980c3fec7374781)
(br 138
(br 176
(k 8 15 0x2db4c5c26d9151be4dc3616c55a41723f75c03007aee204dfcba0d22cd28ffd3678b411a39027938e9ac9466625dc5be0d09a8c13519d8a838a3389aadd162dd8d4aa369105465a2948ed22d4b08c3f2498469a5a31d9b8080d3b9b81a76230d8133534a1c5a529ffa7e826c88c3641169a4540ff80e0d3b40d1979063f08c2a4135004825d5fb1807f22efe490f8145e6e28c8277119b9a92d64df1dc581a770d3170dc5974dc233baccb82fd3098c662686c6c8ffc6a2f771dd3207372cd32c6823645d0ea32ecb9be4611b64eebf156909)
(k 9 21 0x1d86dddb21597054091d0c85f3460117823208080b97865044d2e10dc49e2b361043a0d093192c04e4924761109d0faa2fc2406637775918c2a5170a15f8498c96ee23b302a2e77017d30a8ca94241c4931ab8275995d36920d23bac043c41174260d0bb893296048531b2e96c8c96412f17461411f8c346020aac64151808566c0159b642b160245402a31c92cec2e80c1a3f2e048e2c67700d287797048541c6314211bb8cafc921208c0e4706d08e4d4308451c045081c8d5417019f879b8eaab01d5663190dd4607258bd6cf64d88d9e178a9d524b427ab85c1751a183b630385dddd611cba0e633718c9e5d0eb65461a31a1c8e4f0f03496a55597857178cc86cf7716a6d275c35d8c2216baa782d2307a1c4e022ac4e3e5e17e4020f178cd2c333c8d50e2d146b62d1fde86ea36b92c8e054ef16875a938b41c3f1681d3c5a938b44b11a8c05561a9fd362d1f8453dd4352f4d0cc15119ed2f420cc35cb6192c5c0a233cf987f331e4fcf60503bdb4b807056c0c2416e140c6a0083c1ff28f36a8fcb63558fea713e46b826092cb6295a84d2ac8860b83676038c8bd041e0995c2e0d9b247ea252cecaa17f47fd1a93c099d0f002992c84919be1b977713cea596c92d3a5a20a5cbac951831849e6ec8c3b848051e35d9373cc470cf9f309bb218a8222092422330ac78646a09a51645a492389ec69bd769))
(k 8 16 0x279665997f52406bac04eb4f471566949034ee3789b1978c6b3760283b4731b64bc1d86cc63f92a8928202861689c6a130ec6a114731836ef9618c0f136c96cbc2315c3c7ff1980be807e8197e6a368681b198086a852f7d5580d1a9f4ee132f594b1ec320bcae4f2eeba2cd7973509c8ed900818ed0e8b9dd92471305cee97037b70a698b24b036c90f5df4118049c11c063a05d76102eb27e1a0684c0d4784c9eee570279efa0987b4b93cd5dcae3f907717c8e95c2e0d278d857018d80878ae7d33c4da405e1cae067d07fb01b4809dc054680c332e20898ae770f6309))))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000100000010000008404000000000000000000000000001, 0x554515400055d5049000000000000000000000000000) :=
(br 158
(k 7 14 0x3c3bb6cd0fc050089ff06009a802b2031f0ba2f07e2717e9a8b42d591f0183ec2084c0e03078fc740695c26b20a4384c0fb4c8d23f2e8dfac60203c02070fe4d609b8949f607d8985615b39f81b1f95889aa88f22cb397e0d2b0386fd259781407c85c07f81f29927f8cecd0d41fe07c9bf41fc0e0ff3551013147)
(br 90
(k 9 17 0x97247fb00c0b95cd4ca1e6321cea353b1d15c1412c94d4b62a84b27d9288cc65d1b0dc968610a9ac6032ca74cc051c0d5fd7e1fd64cc1648e6b025269055a65eab4d3186aed149ba0d8c75c5f16038a727e9b8eb3a0316c5b3b17eb8d77f2a814a4c6b34a23964a50a88e32693b17956528c9a58c7eca1351c2ea551842965351ccc5fd08eb211cc4c21f37350878125a2534a44b690101a8f173ba5c0d3b8062c8b1d6fc191da5ddc026e1745e74ca4b866610a8b8047732934b20f93f4659d1b691a437e83fa4fd2312c0c24846bbb4e209134e2198a54e05bd0cdd564edc507f919de8f816c7fb4dd12d727e9a8d71da0e2c621f338263175038461b834845a050b4ce5200898461b6b85cc5651c2317ee255d7148fc2309bdbae4fd0483a99725061c5123b20ba8fc7d1e4238db820dfbad4a3b18ddd71496694ac3b43f6d20662f45804d60412034d0d4ca08b15342a6b93f69462aac350fdb769c060971d9)
(br 82
(k 6 15 0xca46590a8441a074ec1400eb2353b1785c2a1b01ab8741e260ec361ec906c866e020f80e9a95c061e3fd8130f028b406824b9d2b)
(br 106
(k 8 19 0x1dc4a59a640edf01d7c767711854071284a791cd186f2594411287f212d981c1b93054a638a4d2472978b0e45e2649f61fcb88ad263e6e2f8ec4985c9fe2ffb6cc65159d97d8f5c96389680c011585e0738b5cfe0298c7e1d17b2a94d415b2a94875287e652b634992ccc92b2420924d0181dae2f81850b4c64d59088ca19192374101094bcd4108010b9f80c3f7f1f08ac8088085cfc273ab4422c52c838271f844042e1db335064172fc8d641949d9b1807350023eb2117b2b47)
(br 144
(k 9 18 0x178d421eb8b4024b03a760ee9b5c3f3c013307425138026a7bcf19c98ae0302817c8785c0d555ba038e233b06a63553ca0806050ff6098d43c5a763ca0882553f7b2b071352503b208141aeac620814360d3500c1a428d62d060e06979275c71128e22530e4804923b1fec7e12855ae12918eedd94095aefe3e1594866014b8ec8b0094a0e152c3191e1b35d6c7d162e0b868d706c2a0cca069a8385676490fc1f9383feca8b013735d0e251d8760105524c70a248890a11232d05a1a98daedf32f6aec0f264b690cc360d8cc46e20ae231fce78dc231b4d34d0a1a8112716b5e2c5225b48cd341c318b41bae1518c4e2d43b7d04272d8045a0d3702faf161b2b01fe3f298ccd24916c981bd720828d22d0b4fcbc5b23fd7a2b60924159189492070c6024903a3fccc0092854fc6324ccc7e7953655921)
(br 138
(br 94
(k 8 13 0xae4126826410b8d854528c94a4b4b9d80ff1bf497be1a864a589370700e33350250569d9f22e070d4ce9407fa5978528d44c0e2fa709d8d9420896959e5bb7c922511a8cc6663cc9c2e330226b4a4b05f33a360219e868f69929ce4605e240a52e9cb835a56d98cbde71350e5dd3411954a05195be050058d04463ba1e5d46664798cc9478154bda2a1384fe64b28dbe4be50fff0992855be7707e027712a08efb46c241fc80fae05fa743a5318df3309411d8463637c63893b2086c542097436123b97bb)
(br 80
(k 8 22 0x208170d0898e8c2d8bd249751814b66a631ff84e132e84e15678757a3305c3a332ebf834d4e759840847da926a36023908c1f8b81451b245c46777f35149585b093a9789a85174261d86bfd2857c9163329bca5cd41cdc4395d26c6034d4aa7943938565b19838d307158b6331aa158e9443924d4bf5c790ffd4a0afb5bebff066f2391585437518345e533f96c6c792b8ad4a2b828ffcb31c88cdfa178711fe64d4c630695eb9ab28925a388b476010a466870902417f5ae87031b69c2a59a61b3f844a9526fe6a0337169ca9235d4ab696c1a7092333c80a940cc5f72619f2993331a14374a05f726f137e806fb42fb373141fb4798f264d824fd3514a6a39169269c52f6807fa9e4d824fd4d2651e0751e2fb47f83427199240d0727e848538cc1fb3a960fb)
(k 9 21 0x6f8bf6ed519a8352551838bc020b95838df8bed35d1de4c29b3c5f6266a193461b6304e0498d4cc326b300a1b1d9fc2a2e795b352b02e66533c872552e932364e11894ba555b28c891ca0954fc04390662e39159aa9c2bab0281913fc7e8135428d978011b678ed4603958158bd1894d93f59abe4a6017350900b7c942a5197a48599fa24ace416c254a2fd844766a39978b3718d4e1508f5ff8ed8d041b37c0e0530834dc28dbed93f1dc02a636050f20205598ef3c93048940e660095a083ba90d9040e253b8a9a83b713912449390a83195df8bca6a36f8d97e7f0054c15b1824cecc8d94960e8128115d18cfbb71192e7415df96c022f13af409009f81201088ac7fa0097c03df8bc028215029661b3b01434ab2143e3fd54a3fd945d2be407c905c0bec0e1fb42c0a941f8b95d1859abe43a6e761fe947e03fd8c44325122f4625328247c811b8342fd87c24772f169a5383e0768c0a0d0bba94651c3aab18a3118be4aa7905c1b0e222cddd4a111be17ca8c0fd89cff6ae2bc3834335b8bb1893bf1387cc2526a0890a93a50ac2b134dd1e6fd352959b0624e95b2831a8342200d0a0fd08a6948386a0687482052ab181b4e0b95c9d4b1ba5f4c876c8d9d924125044a86388974c5652984923b15d18821b34d7c2730aac3427f929b97eb90a1798c0200b8a499e720712603752b3344424e4a8c46d9d72d)))
(k 0 0 0x0)))))))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000000010000008404000000000000000000000000001, 0x1554515400055d5048000000000000000000000000000) :=
(br 158
(br 84
(k 8 15 0x2194456725901f5f290a20743959ec2ff52ac81f6674b26c7e00fdf1fcb4c86e2324c9df3b2b1301fc0e012b049ba18fe094e8889807f41211a1bd1c9fa890649348dc258f81f6374307f434e2a88021242b2fd8fb141fd289a44c6e7e0389c012b802860fe898026f1ece038566e2f0923e13505447f6513808ce3f89cf6171f02bd500b3c7ca20a0d9046720dbb7c74e5ae628e0e41cb2d42573b2089b5c2c95988f87f60963)
(k 9 18 0x14fe613ac26f6003bd3a8351c4556da002009c9d9be014139dd7ae0d473bb182089bac1a2f473bac81901fa3f67b6a0c0ca08767216eb82606ad9e57ed77163014aee9034262512cfc6d755b5903425368b775ae928fe201d43814ad4a796c9a59a96599645b14aac0f952844d29712496d5f0ecea4f0381d3b03a68112b29c9e2b13c563e114707296c301c8ebd61c09340fb296d01f64d0ac4d15a78024fb7004565ba904ce225278d2711596ea44fb7650b6b32b958712a83eea40112db93dd51d8c5b83a0518d3d1fe62948451cd71484409968fd0207724342ba3fd8c228e56b204c7e0081456d746b958c0613457ba710188a38486be7a3cea95441120a0fb00a1d3b208c20f1d89c1f630c09a40d4f1f01e3b2db14740a4f04a881804169a51aa21a4b6a22b036d80a570012513e90b4a2b63f874ea51291f590ba050e83f240a185ed38900dd101a11f4920c610fe0a1d592d49edb49008f8882d9a5444f2583ec0c0d078bcf106c56c31c97ec141316ab8f269011f14e7f0ff42d8d018f8880fc834ea3e512599a0680c5a3e69289c9485b0c9a40117c48f8431f55a242f39c3492ed7c0fa65b6ab5107c2eab07da942d448e524a5290870e958afd0897c047c24a1cea3e52b6b2dace013e6359c2206dd0080a671698c9615477a402b27b0aa875931924035259c564b2880d08ba2fd74731))
(br 106
(k 7 15 0xbb24db11136a44385cacae5f396e87b07d450e56662d499e48f5485d07f834d4970b81496a21a97d283283e04227b28886512ccacd42b0b8172b33499e564851c068ac2b83fc1a610353cbeea0643c762b2c835942793f2993c996fc38a08cc982b20df8823b792356a4e35a5216301e4f088cac31781e2f397118c6a1172d2906632caad4a71932149)
(br 90
(k 7 14 0x458cd574a3921448770295a953a01fa2ffa940c5269158d4771f215900f2781d340c860a89a3e03810761d0781d646b3a8e018060a2b03e060d9d0900f32a38e93c754381a21c941a772acb2ea662934a784a870f210aa870b83a7759ba85a1957212b63)
(br 96
(k 8 18 0x2a848bc768e776181a3716904aa7928c5fc09c4824a37c364a0d15caa5d8f6515d6a0477c942507f97f1e0d754f09eb55f81a6aca9b0f1751e0d032caa30f0142e0f13c34ec6543a52101f12c329419b53dcec669b1c908257c391480d0293c2e062d4739c174305ccc4fd85d0ebd1917b0e218bad85f83c5f26a190b81913ab80dc4863cc9c4fbf0c8ca865fd7725c8e1b09e3b03c90ba8c345af59dcbfc951968f717018c9173b80c8fdcb05d4635029dd0caa6e0189e23438d90eaa05c6a77372a95d0c3fa05ce25507818dc5a1ab283a17118b566ea2185d5ce484017b68c1e9d5f2b)
(k 9 20 0xec1e07868bc03168f6762f068283b208182d3d81834146a560becb6038ecea0f71194671a0324eb52d835c5e6331944f1a223285c1e070456a4a0d0953dec933da2c4f1185c441a6a1ec0c851aa0cf60e3b3709486196eafd1a832d34816f341c9e61814e8875e9583c0e223b97cd506d924eacd2278bc3e5a8d49e56f61daac5e1101c5ea70c84534cd26b483e94a41a74c1c5e0f13c1e2f16b88337101c1e961101a4e03ad8b51cd29a0b6ca060b9dded0e1940c1a4e4395d465a5607c5be22b0686543a344f27169581ee8816e8883403a84f256dd772f9a96a4eb74335f3886665037f169a64cc14297d4e27c866b52f9a5569649a156bba35a559086398508a6c5fd97e221786dddc434afaae9408b8a9407f42e4a365f4d8781b6fb753c1e1947921f887f5dd4b261181e4f4dc996a49083b0d129b29e0f3b8ee0d1ddbe4f2396958529a9a5cac737d8e3752c083a02d28b7b45fa1a8fb340f17c294a11169e2931f005d37f4dc28a50be5ba791d438b7b586b2495f6d)))))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000100000100008404000000000000000000000000001, 0x154111100055d5048000000000000000000000000000) :=
(br 98
(k 8 20 0x32c2d7fac9208481c9e02b231c92dda12350d97ec1fd07d260f84d583b059a94405c97d0d01c5e1a8ed9f6093ccf45441b9057c0be80ac08ec0efab90d4aa682a6f14c3215eab11be87c3534df020a5baaf1f955ca88357d5cd6c881224ca4db49ba4660ea504868dd44e98a2762a29a240bca57265ad1b0bca6657d0373219225f429b915057303efb8e60c3e12468d47356b905e3a1720aae957c0949b2c415c97302cb0320942f2c2a123ebe0c86ca614c7cbc1785afc33190d8fa2a3b1e8e0a4acb951238f6470b2d)
(br 92
(k 8 15 0x8d1aca52c297d096870a02c768915e5dc816774c9a46a14aad029215017ee2903be89e49b923c1997cc84d6846716fa5c762b41d2e231d846e3d647834b925034f617619788c0d4f5d034baad1b0a466599d93d72824248ab4259f6b4921666ab455d99d681ddb929c16fa49211ee0d10a0405b6aea58937236ab5f4435c9252f12095f7322cab2136ab53a2b1869a0aa14fb5a120dab412568bc762b8b25c1a270bfc0f925cfa4207e8ad34da522fc66ba1504a610cab4198b093685b9a88be2e93c824210904db2235085daabdd39806ae90484beab39dc83b97e9c85f4122ad340b06b984273084a456097d5195)
(br 158
(k 7 17 0x11d7e2f0c976644c91d0ea2692b4546c11ce7ce5b708ec6c465f1b6e551150b036b729119a299299a44722ee1206c3a8617948adb40445a8e4f15826bc08a38e4960b51c535e1951c7dcd2a3d7b0564778a59c42a393518471111a95aab0906c3aca4f49)
(br 100
(k 9 20 0x578f4425e272e81c3d56b98231e9bcbc9e9236b9491568f45652fa16e232f279944e426db90bc2417028f44e7f038ad13979bc0e523781412048b81fe3d532b42e1a91c1c12fa36ef80e6f39512a604be874ff8e1b47a5edf238255a46029040e02cbdbe07232e80f8e21990e173052081c42049e86b8eca499bc1b61016646d56885720e2dae5949239849d8de02cca54469e1a06536331b2da24210c822194d4987fc1916e193e8595a369a931b4f52c20c2e3c30c7b985d472752e447a9509244408351d7242118467d5d0db98420995084ad14a5824f41c770ea6c1083825744ec7042367d1e86b28434ac88230d6385d1e0fbe5c90412054f25056097d025cc093e8d51204cac88357114b68db721782c850593fdd128e2a42ba4d2275720a3d56884bc5b3b81594410a8a52a494f2e55e952b2d)
(br 142
(k 6 13 0x193b8b52d7211081292194c34290a9dcfaa71685a834782fdc230a9de06ac3b9e9260f945dc2a526a16b6841abb9ad)
(br 147
(k 6 13 0x498932382954ba270d049ee4911d0a950a82f6f86ccacc144a64a15c2ef6e04a0d16a382c48da21230466f265940e1a0bc2e4205251dc8ead151b)
(br 87
(k 7 12 0x2e43a0a97cee61169783a230557c398a97c240e8e0681cbe151a89c5b0352d0a06978b414ef5a56934e60c98eee02d6848e207471a45e2db951034235d1746c34d1d3423b9072100a5fad035444247035bc46238147a952e4844682138148e2a1bd248e152681a07b92d3b)
(br 167
(k 7 14 0x14cfa1916c165e2542e1655073f8f42fb9c14215583969ce1705c2436a4412fa230b150147ac701cb405478a9fcdc053698e0aafc3ff32211f51a9917e4420e179bcb9070ac78612b49cda49f307fd8e56848da0e367f0d09c1206aab297d5c8250a191cc6c1c190263cfe01f1c4237325ba2cc78f3f8e6211bb31720e096f77)
(k 9 22 0xf522969329c441b17c7a0d65932238c86e05348156a546923908f421268fc99a8971cd343e5f4b14d58e4b74486d0e3d02cee1d2fa2606e40bf6ac67ea38e4512f91c814a88419af445320e171902a0d0ff938a2472fb092235344c25110c0d5a6b34699084e6daf09d123b8c9563bc28646d2d2495108b42a186b4150887a3674a987fd120889d3606e4150a4daab0856d24a624ae4a6232154eb93d0d50a773694d723bd58d8be0b36aeb0892321dc1a5f2156ae49e4cbc138bda616970a83e55530c81902c3ff04e53698cd7d1e973a151f1e83e86c7a2a87604a446530d07c1f2929c7a883e08ca6990d0aa8d58bf735a0239486a1c2a19515cd6a5402a52a2fa01ff615c9242b5a3619057311ead2585814061c08294a8be94c461a398a80ad395910f58e9705431c2c1c3a32b79111bb83a773b5ce397328c1707fe4654390382b5a7b0a121e824368e8d48e46398bc4707108d88f320294423029bcbc11f9da41f1c6d37824090251cdab9514a8f4797685c7d0b731500b2300ea22b2200eed06a8848d5cc076d0d45e08d45324b0910ba8de1083826e5dc5d48924122d9ce8f61138163d2327442091b0d0a83d17868240a193f81a92e66e0642e3ff82884732a9052a211e8396b88fab9519552a53a3c72ab5c9dc1a235d0745fb95584b1136834be6a7a0586a2e9542d574e8f25d6eee821b10c2347429a6235c82ca619238ee872205ce113fcef0b232a069e8a6815f09df)))))))))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000100000000008404004000000000000000000000001, 0x154111101055d5048000000000000000000000000000) :=
(br 150
(k 9 24 0x2bc29ab14e471f4699414ac9e0d854e61715c16f30ab745b8ffcfb3a058343abe7306dbbdba62f814de9e06414ec1d0b8320a01806a273238d81605554b147b605c1705054740503db912380d739f44ba613aa877d61b9d4f8769f3ddda1dc35f0be9f990c932534f8586c0c8281a5e58fa08e753e3e0340a3e06152b08f9539ad6ce7208ac54067b8ac640d6513a9f1f159383e29946ad071e8a1203afa5600c2a5537ed3a568e4f350ae5609c2c731b0285f0992fd86866be3ffdb17ca69f4bcb144465639a3c5425644b3dd7ce60693c569f0300a917301aac26e402c0b86fa73055561739a882e8e814a21204a590572063e824ae94c7268b406f302526a51587649e585311958fd388f1f477d23c5a030d836793b528050e8f83607961f4b4ad2c25a4c7c2b2ac25720d94819ee119596a9412c0e2f1b11e59289647074292d2b0a72df67415beb2c6f05a59bf6620fa6fd989583a0d4e81cec9e6a6181296355da95cc4f05cfa310c4ac064e739f7b08f1f5cd591f062b03e4fed385fa9f03e5069611e129f188fa35ec6a7204874314dc1abc056acafd03a3c0612a201c68450e92c72564f039a81aab12c245a31590242f4f824143b720bc0e46790b3d)
(br 154
(k 4 9 0xfd80d26c6a74692cbe7b)
(br 162
(k 8 20 0x2f8e81454625489d1a512b11430865520c99964991fe4f2a9532a40fded81f911f266754d23938faf8be5115856fa2a12072610b0a91c3fab8350e19af4c2d1499d4b62daf6a50e1656024a7d2874caac32450f224569e3e51030aa4698a0c991981e043a03814aca28f72a50dfe05986dc9e6d939aa530a9664e3e50b7c3cde2dc4f96721bf48d49d28e49e0f378185e04938cc9e24c7d364f015366f15168dcbf968e953bc67cbbd721f37f946ef54f5a5c4d0f9381f5e9d5b60fda9572664b865521f1d46a4c0c036d9641e1687d06fa4f472b1acc2750acba1662c60b6fa29a9189642d189649c08afaaac9118563a15a916a56c117824b28d27477b)
(k 9 20 0x13d4a1e393ac665d518662f052b848ac189580a312580b75499da0147c5a4541beb19522746ac8150fd80a15228f9a944aca40322814a62337c234505fb81602caa3e030297acd76c6988544613f6830b8f88cb4ac05ad118828f95b5bd816530281e6685817dc75988b4ae151195dc825df0b8c6153da281439814c7b65103017450280c645d029546c032328c080785819441502b19580a0b2d4a206d61201652148c6e64c2bef9cc2e1203f7c123703c2a8a0b02452055508a52fb02be0785fd6411ac06389ac1e171ad2c4b02360f31e030910216171d81d7ce72b204562a6b190a4660185cb299151297cc6fa06c0c03874e96c8c740b0172b278bf69d6b1180b6b37c3d6e23eb0308cba2e86c5c11958d73a062d039b85d796487b09279d40c5a0ea758c94230ecba0e974dc0ac0609db28874de05c4544b08a3eed27854460b2b3100b25095c85cb70f1882fd32593c8a6b07d0afe5a38312988c5311dea783a5e070b462037b02c418f845290e9040c73151916e1e41530b5194516e3e4500c2e3252c6230991))))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000100040000008404000000000000000000000000001, 0x154111101055d5048004000000000000000000000000) :=
(br 92
(k 8 17 0x1aacae4ee03a52ab4b15d4645439f2445f43157b85b172a91414070bbdcba9e0b6be0a4509f22c0bdc5402b29460b195fab05461053785d1aaf80c9c0e0a8bd17e0af8973e3b3211feb91d019d3278d26abe730b0165743399440e2b1e120c35fe858142abe4682c6a6202954eeab210becd3e8e85c9e3c854ecb70bae44e151a84fba480b128492c4f059dc840eaecf823c4e1fd27c90f04490968f5502e6b9634c5ec1d00c93ba06abe05a8e7d0df572da0be86760bc2cf23b7b0be150b018be151d0282e5701914171557c8a4a058a84a4b0ed7c750c24da17c629655048994f3ca442a310c4bf565593c954217aad2fdd245f4085e3b4b04dc8bfa820328f55a9ca52618dc967051a351f5ec12e505356a26d2b)
(br 106
(k 8 19 0x351e9e59a7d0354b755c964ac02f7a2d25a8a8566b91180cac9934cd572152a9841d1c8b06b347223d7442191ad1d2c2fc91a1f4b2f08f6601f480b3517ac807351ebe95bd806212387a472f00ccd3d165e4030c9a95b2821a0b281c79108bc0e36378145e7a2c82e0501a38051716bdae4acec516e90d22352351e2165bd964569e2f8de0a4517aa20717ac8322f278de0b3c82915ec06429642bb9779f172293d87fc6ddc9ed1a9e4b1925e799f03fe4b4f9c81ff0e772854f25fb8ec2f4f82c6a4f3d49)
(br 104
(k 8 17 0x250580282dcd43b6755987fc0346e04fa274e60baf1087fe4de24b04e610b2b914230d0147b457305c3a27053d61503ba64b7d990478fa5858142e151906a160d0bfd3c85904de051a8c98e734ebe9c97a33059928fa5855466fab815f090970e270752725438e9a6b909c342a01a0a1b4b3942849de7c399e64cbe2f84884ec308654ea3770a89c1711908371e0150a6a120e884761788ddd944f9f4ae8f2f059b4b4f4050681a46150050a84db88503ee4127c460d049e8466f128847a151b4f)
(br 162
(k 8 20 0x1682a1b2e8382e05059585d431fcac2b0cbb9140c0b24e3a575d1580e2b0e91c11a64cdfc118f406b2b619138a8031d059140d9148e0b87e90d09c3a4b5f0910e773f81c16b20282c0efa06c2c0a9dd0c06576e3f8b53db40392b8581754662ba98f849b55609c66a72eba45f378e84868126d132ab07069ac2c3a2a039681b0a84819dc2e8ccb20a8580c253da4e91587427815b4120493af85f068761c9e21938a809271752c0c35424be4787308ad14471b49e162b2280cb461038ac05b08b5b5dee409025140e025aa4e36a991434191649c03b9150bcb94f2389416072d7b)
(br 158
(k 7 13 0x3d8bc1ed1c6aa6b2393e80e991a8ec07030b27d0b3cb94ca3b7b4d14734da3e864193ea18e69d2a80c6a36204be1a7b1503282370d54e838f55932b21cd3a365f3e88c345f288bc462a1600b1b0d0a88cfaa28a1211446126d4f)
(br 176
(k 9 17 0x4b17d1c05d646a17d8189416028544a1d3d035cc06815a43a270ba1663974b3639c837dc029cb99aaf869a5d8e3a02e3c34d42a8591e2b8faf9443514818a21b3a28b981a053d1541db71be40eaaf6a1a5848050aaf9cd5e0282c0512e75da1d55af80a39731e849dc425e18635ab184461a7a0247b0e2988c9c0765014b43c8ea8c293086484184fe2e150283f4f4530cd7842f723350305c6eaf17fdca019a88d1cac2f8b914ca2f169961a03409238756674a256029352b05d0c0c3a7a0df2052b258561d27434be1215a3f5822f6829dc46aa02845e706af9cc0e77150741d07a6a564505d2c430d038191c6cec03028340b0e8140501874f4e62ea74e60e8642c8e0fa60492c1ff2f012791782874ee760063fb13a4c5283a71dcd42e8182d5e2d1e82414ac9ace95bd8166517bdc295f0e676b7bb6d)
(k 9 21 0x11434bb814078527a66dd64155b8413085d7c2a162bc0a0616c4e1a2d28a99582a2b039d8be5e8e2de4c5e2b05f92b28ac82d2b179cb680a07368da0b23958bc9e2f81a0602a986541028f52c308191caedee421082976e190ee325e0a966190191c5aa6564e92ce6471dc3a7302b942af23b8645e0d3d3b1022bcb4f7b0aa5d5f08e068a0b9045633ec1285cd4f73a3a59a285301547063e699759e050580a5d05c5557fa0c2c6385814ba47d31d8f9aaf812b257c7a73d3158be762a05416be45025639042ebe370b3984a8a151f1586a0b7b016415f1be4763d698f190ca4f3d8e4febf050340a128e8e50469b98a870867a63b355f1cc54a203190dff41530a2320d0aa2cc81f2885874050cc8a05411eda2cf038cdcc41298640eed51030dfca0b0eadc062a3d850911ca10a8f48e392b0f42a473b0cfb554f13c8e019b4a2215587a72472bb90ec9e2b1e8561d3909e16470ec7674248c01ff9d17144863a7323914249e211783a790863b028328b3a65bdc3a22f6a88f42442328240e9fecf60b8f4cbd73a5615a78af5d07030434b7589c3a3d091793a051e8564203bdf789e288149e120717cc847354393c0e2f04a98c22b450240e23998585e398480c8e461a15a3c2f2780b0ed7c98ac7a1ada0380e8f8f4240be47b9656064e9cc162f108fe560580da64e070d371c2e64f038bc561d151b)))))))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000100000400008404000000000000000000000000001, 0x154115501055d5048004000000000000000000000000) :=
(br 100
(k 9 17 0x14c05115a8a61d0282ec19daf12c173709fe062cae64c5e17829265927a29881f0385ad459609888cb42a0b82d232b9d62e0f4711c25bb94817e43f611239a93cc5640b14e5c364f06dd61e328d4ee18846748ee484590786e32296182e0303fdf44605814b262078baa31683c82e2430ee6a4f18ad4b37a42c600df42d91c8c1e424b0af686a328d58c457580d5e35b90cca8b24744bb5862d16655b409219ac6b0bd182f0b0493884a30e884570240e16214350832635c87f41f5ea4c07e98c12b2b910938170b0c95c4e960610d846e57038bcb97911cb25d74aa48a2f07f93cc4451be5b93228593cb413a384eb2b9318b6115c8f2092729119261d138c88a622a538d69600ea4444e20c641d22d485a4e8e0287443028b63a05dbaa4bf205bfec15ca466230b27637d9f11aa7b9a5)
(br 92
(k 7 16 0x5fc1330ca4c45916c62e28c1cc631da8fe274f18acacc632f49c1abe81f2b531ad91822b5308c6e43a1bca65917f58e5c14d17966a055c8790887dafa7c06dd01aa2254b6a2935af686e0d02c1a0a770ccfb189f5fb96d13d42072b9bd2e452fc0e1a2b83c54b22f5660fd5597c4fd5a92ade5f8643cf18b6309)
(br 176
(k 8 15 0x375b80e07f8b4fe313cac8620dc9c626516ac85b59af21cc222194cd8c792a82ecc8c842708462221683c46068b484430b4a6bc65315905c228bd79ac19138322e22965acc4376495c842e89fe59019091845810be56e570e8a9a8460f0345ea691909666b1a98b182e0bbf83d4e1b2b88d06188712e908b95c466a11f21b2ba6b18b2311b89c96356b514704829113f94cb6211881bfc8f0e459fcea9327168c56403c74610b1f668881815293f852c20476d650619558485a8741846ea0701cee57034ee27ed05c2a0aeee197a038696d2c25441d15c8417c95c176e8716c3a118bff6b07d985e3343ab8480b43a38245a0eacc12b6439dc423bf58c818d61703cb3752ca4c0c81358440a1d09054598fa2cee66a95727639f)
(br 96
(k 9 20 0x2e64a2567863593c2e5725c2d708b9049f120f2ca388f612c9bc57b70dc034adaa065cee4f079088e213bf2857473b82544104dc068e7716e426d288432aa3448b8210336a24ee1e2d40c2137288a3079543a772172c98bc034084cb88e2a321093c4709c2e5d2781a0f472166b942b260591cbc123601b3a3e870aa576da74ddda29aa4b2b907611eb26b9cee0c8b4ef2a39ca4e49f7a2b83d940c8489238a4ed956d231123e518dfb57c6f4398427090b422d36871d07ea844a60605144a69b03fd5c0eba98536b529ae64cc36ed9a388e239d43a0537b44af0e3b80c3a5f6121cde1d3b8ee032f8143ac2219705c9e619b05702a3ba85cee611fe5364e6605a1c4e4f0be1d45b789d52750decc535709bf052efeb07c9ab92c9b427e84af8b4530d046665503fd2e6e6a80b5caff782f3ae1c16da9ba302cbe473bc26a4892705108ae151184e17e44eea063ab62d48726b316b9c6e0280c3ab3eb00e6ca2059bcee1d07fcae0310e4c77b3b70ea0637219080b04dbcb8ccf82a22afdaa215905daa352058766d62331)
(br 88
(k 7 18 0xab689f3b0b88cc4ee1b8c4ba35328741e4f4b8620d4704811988351c12512fcf938652fe516329b9099a03e41dfa40d9e8d08e6ad40b3e2328b68242a88cc51d8487308d421d273ebe0d6d0491c36cf8a88e093691ad8950294403fd140ae914944073eda310c411892ba380b2083c4e655f94484da77232d)
(k 9 21 0xb6273086c62b30e83c4413a1d526aaf468b617308ff2d106fbb311578396eea720a633cb2709d1a1b291899564290c80f1905cba19176cc3a1b2783c843b3a8b61917af0ae614385c1e65212305c1745d844ea60f91868b6458f8a80a478cc0a321081c22b588ecdd4050c9fcca45af68989a83fdbcc640f9188423309d3a31af8d0333a312915206b8833e638a748c84d423091108c118f8441bb441c1f93123c62071503424d45aa20840e06a993944fe05406b94429baad1034160e22b289e6b13c2a9aeaa2033103fe29578ca35bcc1f9513110969023116bb4e29d16a4e114e9fc748d651c7f29d660295f29a0e9e461af8291d847c091e4c21e47fa429469fc7442772702910a5acd4ea91f5b0fe2107d4e751894a58e566320601f2929a1934b44231042334d9fc1f532700741fa963e4d23c38421fa95b0302e11db0a84ac8b61830eb6b209ab22c8d3c8eb4da68cd0eea0707e4c443439d40e2a0bf2977590c1ff872d92e0f61038434b59a5c972e83584feee59354815090c7ca10f37914b22a12a33e0287452593b834191188ecb7688d64b55603406a6ed61aac97ba3080e3a83e5064fe8d52632cd00b5b1f0b7b5657ca20282c52472f40c057f01fe11018c9dc3a8b3268a2996c14973748eaa230b2d1521f27f41f247611648e2ff83b8bfa5297561100e2f43984a4ea86a33e2583581d6c46ef0196cfb94a24f8340282c073e5a5272046112980e7d6432c3956d))))))

private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000140000000008404000000000000000000000000001, 0x154155505055d5048004000000000000000000000000) :=
(br 100
(k 8 18 0x1a5d0a9282c16574959e991683401aa9ccfa1e570a80b031b854ae3a6f0702e1505aa513220edb82f2fca14b611014161a37354c65b15cb00c2a1d11e180307c283f6b53489233298f9381a336a82fda0512060b86858152c24172e9e5521917814c42513834b619450b4f2188b576170681514019394cc2126f1782e0d17858aa152e95c1d3c0b2b8b41ea916ca6571902227069282c6e2d2f00d526f0c924031145e4985068964eb5b92cd28a52711c0a495da1b9c2d634f21)
(br 94
(k 9 22 0x720962f8121858530cc08ea3b4ee70dd59c0a59023ff0504a991c83f2070b21a9dcf960bb32b305c30660ade088548f973bb85e87354ba295393ab8483341849fc1e920bc1a297d0533ffa041ee4b977249bc0ada0fab7e7152e82ca32b9be87052e85424b75187802a3fcbae15c854241e77276317c435c9641990daa4a7103fd0ec63a0b04a3fe8ec548901b88bc538b8d8520abbc52b283266e4741c0b18447c8e838781ff94e24179847e0405c2d4e295cc0b9c74de20496d3598bf615036241f31aaaf8282e03028d8861d85c6fd6305d92be205e2d51f0d81ab848ba050580d2e9b4be832b8583809d8c5c463a050942e07d2d120abe12308740aeb02d4e1b2b8487e5a381a21f34445a5905f872a8a45d232f49319081e0504406c6593b41a174061b070685c2cde8e2ed0cc659210ee425f4e80a1b434930d0e4cb5422c6309745e0537a38484b2a9e035320308dc9f5065c80ca44209a5)
(br 104
(k 8 18 0x8e5f759547d2c8448e85091bc6fa28342110aaadf433188a0d558c52c9412bec7a52cc1a21835542e9e0ca14251f40ec28850d126f5f04d283a05088644e029bcbe7ff5295cbc2106a7ae84f0e894de772f228862abe8343a89a5048310ec89f5422785c12014245e2b8ecc8650c0589471513c2e05c9f4a77211b0bc8a029de9446864c25e63559574a4247025259097c5dbe0d0e8225f27b92e411091898c45294124e0d0bafc4878090522807968c4aa5e426d0d9c82502b9dd62d2f1d40ff37d280fef6b9d3c4f7795)
(br 176
(k 7 19 0xeb5f6391c33ec3a310dfa8639292881d2b8850d1c1a2caf9dd742dcae860aab2112743864a2831d473b8a876d1ad844c277ab10e0a770144a5d0b8841609522c66d05c0a39781717859e4050581ca28e390f0a68633318a40974c163106fd1e62c748a86ba434a1349c0e788a56432ab264b603f4224e570e79b022653556b32b8f8ee1ec6121643aba4595)
(br 112
(k 9 21 0x2b24ea170161db53faf4a62594888794d41b0865560147ff2795d343ee70e8114e8e825d3e7810a82a5d0440f90f8e8bae789079be84052e9326e0a9d9545baa4742fd604452a15aa6ae42a0f27cb00a0f9088a63e0ec08ba0b877af2c2b8619b9d8e176fbb84e5b858de1e5d3963086757481f21fd9b64db52703fc2741d4806ca4f20ebf0e8149c7d0e0d8143a2186e250b030bf60ea18a81501a6ad806330a2b86c9e0baead4b7548546a938643f63a5ba449e57198be4e0d15ce72795d23960d47d8868906b7f41fb0509dbe0d0582fcacc9c3f60d954ba2f92ccbea63e0885c1a1d076849906d6a222787c3657d529e58782e1d028ba1d028fc5b181e056f064b608fd1f4ea2c9c16066f80b66db39d3c1b0ad4912b391638139c0f05833169d030b64a3f855070ebf114505c4bcb21887b32187e41930a040721a069c0c87075840a1a09d0e051d078a966068285f91d1be0a1da9635102e0d0bac64c8a834744f0a8297ec15f4d03b421ff8792fcc81f2c3c4b0e88dbc8745b947)
(k 9 24 0xa30ea590e0692e8db57c460ea4aa3368dac219019cb112d5f554a8168713865726f16ca2184a6054e7f33d724e2587464840cc769ffc3a223155709fc94e602ca4a2063021621595c9b8351cae0b8a7b92c8dd7db4eeba0fe17252bae8346c6d0e9dc270e9dee45543974ae094baea172b938ec08a1c165245836fe87595c8e9bd1c5402d6d641382a0512308b4aa313786c0b726d05a397836b2c5a610b154c3d28e368063147288cafc01a3bc8063a0642eac43862610885874e68e03b91842130ba57e57029b4168e192f0f00d4530dc87f4381d44056103c0ad50b80e0a82c0aeaa229884bf169780aea03934ea224eb23788c2ec9128848a150622fd5da880f3c9285416050b80e151150e2106aa8157c9c1297c1c5a2f61b94739c2e113f83b0b885ce0ba3544228e4e0293130a1a384327199452e17213c9dc1c451e574fe5f1089b2e82c420d475575034f0df0b858741e072ddc8e74524ca49902a1a240b0d23444990b9721a4688e5b68612daa93c2e236ea5440a549c32515d02c814a8b9bc9e360a5852a190f21a5036752e8140ff43a44168e77053965e94c1fd030be955d0d90d283205a3ad4f20310878238df6571092b1c14054a8b88e235f9bcee050d4f63))))))

private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000100004000008404000000000000000000000000001, 0x154555505055d5048004000000000000000000000000) :=
(br 92
(k 8 15 0x615cb7c9e17494414f6fa483a2a8590420a1ef8690b0ae580d1a8e8b21605022e68f65b494cbc058145fa8501ee485494f146161d2a90a0b02c5f21d2f7d6d02c5f92981414b69253d56c64b89227954143a3081a1d5b299542c4f0ea08860be5acb698e156312e31d18df61d6d10955f4ec0d6dc85720a64547866256e162527b6899128d52c315fadc84c69202caacb6d7d0f37cba5fa085b4d0b09)
(br 212
(k 9 21 0x5e652784b43007a282c7d9e4e492d82a891783c0eb0924ff336e2285fa214298e1502c428204878f815db0781c431e3203a8964b1c64de571f22a149a520550b1f378a64c550953350165b87625ee214d24b341d09184bf9531114c0f93296d5211064a65253b041f5383075340283e73028c94c2419298321d2a8a60f098914c98849a6a496915c4207854df60b448740f2788fc11ac98254c26adcde344b51f269e449042e114087c280adb94cd216210783dca380f20a7814155b9b80a6f2ecb86a2f0ae0b0f876dc32120144392570de05cc0b50e9e2787fc2c8a7383d543a3789470bc9e92c663912198167702cee1785b7934f0c92c208364c793bb2878b7b9254e175a546f121a51c6eaa5d0b0658e5d0a8e838c6cd02c3a950b48f130a532f6d005874542ec722416821ff2f1d8ca450f06657348a4bccac605a1d0ff9799e1fcd25247933b02a9723839952a1e03ca58db4921d83fe0f0282a5d97097d)
(br 112
(k 7 14 0xa69901ff6f8cbb4a6663b9cedf37a9888975302865042fc84482052b8dd3237cae0a41977d0ba27fe3adc3795e5c14e45b2b8e76f9058c1a13b49fc14de1bbac2ad31d8340b616a8140e3a0a82f1f3780c145514a258e8f0b02c2e0f0e71282c60df1d185542c0a3e1982dcda46547e6817d8f83f6923205e242fd39966630781e0d73aa8f86ebf95347)
(k 9 20 0x2e83d2c1c9eab1a8b627592342d053da9d44c08550b0e838964f3b01c6503c4adc3e14311125a3134c984f09c82aa570b0e838164f02995ee76038c4541a4ca0508c4bdd343c1f6fc9c5a3114da4bd641f0bf712310aadf0b228140b3b1fc1a571782c0e1e30825039549c2e624ffc0a681540f4fdbc42efb7eb55b92e1710994524553271541eb70ead5841f1bece7b727882175314b485314d325e3b17d85e5233266a8e328bd0a224d5969b1fe8cfd5901c5e8507f6058150dccd20bcca4f33265a51cb326199dc1e07e4192916a3866239a308542eeb0978ec3770ea5ced02c52cf81df0a59a0eb08b4bc1d05954d207504aa0532a59d8166517a4c2f34b34f252cb0f7d6d0742a1745c76972082d0ec2a04a6da0c42a3b20858740b89470708e5b885540b0a083126aa6062aab3470294cc273369a6053c5ba24314483845895bf68f2211147224891dc1d2d02da1f721950c410b8e44eb98905e8621408e464622e51e1e750e5723e90c722923472225f025ca153f35244f13817dc4dc820a38853ca4309dc2e9e5fd13cca1941f907c48651cd4696683a8e5e11d4712df155f405311089a27089540b07ef8aa70844c25fd4aa0a788e0e894a472558d44ecb9303afa4f4d2f8163))))

private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000100000000008404000000000000000000000000001, 0x154555545055d5048004000000000000000000000000) :=
(br 138
(br 94
(k 7 13 0x699a1ac9948d8645ca640918d337868b43b8c8d5ec1c12a392476ca065aa612382f1e4a2d11c3425069dc1c0bfc964aca1e06f925230a7aa114c8d97611a05ed345b88d1e4d3c0b24a0d54a359a2e964f13cde5589f7e5b03d82ab652549a5)
(br 100
(k 8 15 0x52e831c1b51c5821d069dcd47712946aa32238e4474b85cc4a62d94c8c0c45d745d230b02d5eb51776e533b88cd415ed4169605a38c8788e298b8d4471911a55041c315d80a0e8bfdc40d37bacee1e0783fe810341e364a06894eeaa0b11d722394c4e622d3b919780c8148ee21e11c461e068b9781a41239d6de0e762c8320c928b82e052f1d82e0b0f05e4a1b6f0c403088c44e594b006854b46846e6d6940d3b8c5a211198b29a18a6441531245a4659715d9522a81e430595407028e08c3cba079ff40587a56672c03410730c8e2926cd423079dd9a4e5306ae24d4d89c07737a4d8b58c06a394c271ddc52457336503465530cc0659270bfb498fa54f)
(br 176
(k 7 14 0x5a5473d31c52a399702d6e2717416434b4b8076074cfe395ddf171752e259481f0bb89a8d30685d752e05c0c17356f98c0a388e3b8e40a2cb4cc42086e051c5cbc51874724b03239d81ac617b2820863be394aae839942e8ecbd24c6174c4e22f4723)
(k 9 17 0x2086d2a2e2303fe4b2d8649530cb8df37ff2c7261230c307fef4a6ba41334e42d8b29753255fc72235ddf104ec5c2041a31178f4b88d0e530cb7839941d118d42ea58c96a312c82c17318640b6e23016e69408b7b286f0c92c8a05a51b0f1a617094ee1e13a1c6f2c0786f2c052a81e46410dc08dfa2e8cc52910cbda8ff721d2dc852a6ae4cc1b52c781fec69e079556e0d2980f90b882cd912a9883108c639605c5f702515d02c29810f09a235d0941a1e1382cfed128989a8ba08cc56e1e2db90657203fc6f9c90dfaaa0beca205d344603353451e0db981410c41ba08ba0d641c0c48da6175d0b423b372a0846b205fb488185d666230cc554469eea0345de5252a81c761e59f6bb038ed045aa049e9a5da04b527e5b181a24c5fe1fe81902c631350f03c750286c1e8381590314f25118b4138afda4a2d0f06dcb2813e495c6fb7119282e62189c526322d964b4bd1c2c9d4ba23258309bc5c3aba4a2d3b99223074b255309945a37c92bac6e77412f1ee4aeb0945a460b3b83a8f3b8d8ba57379dd943c4294af41b32c18c6b98d1d4821b2e8825e8f32846313b84e171b0fe8ba4302a3b886531c081b11a543cba0da0928461b77934f0741605174de9e4b88cc6767713d041889d3c5f9fd3c166f2537c82058b9bdcc1d35552ab5fd91bac8b350fa549))))
(k 9 17 0x3246e070741d158f08c0491a285c16050d1f08a1b15028de1a860e8541a237d0741e7d1f42fb7694dd40cbb0322a860e9844d3546a0cb26d1f0c23e85548340d05a7b19f41f0758cfa1e3a9f412890351054c910f9648d91848fa4376b9c2e7606f9231befdc3c4f0780601c0bdc1adfc92edbeba0a018544a018541c5e4f0b733ac328b2b85c9e07178dec71286f0306848282f03858141a14e5c0b4b83819149eba03b966f55069cc0a231d603192991446efd3ae24059e4ca737b7bbe87ce80bb36053a389bedca6231c53a0c69b02b7852988dd53c0fabcaf1103c16816325018e6045166387035113c1e8b07fc872a83cba16a60781e2503d55ba16078281e250ab9db9ca02c7c5c176301889037b878e62a63828c81e209cd3a5d4523090f21e252e854288940c1b02018967403c2b127d36b981b020781ee89e2983605541542a7fd11b0a234cf6c08e9bc1c8919b4cfa2097674153783414165e104165d3940b904f68a0bbd893bf4de9e2f1187fd309541c0b9251263118064905de9ed3c5e07cd18e0e2f4b3191))

private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000000000100008404000000001000000000000000001, 0x155111100055d5048000010000000000000000000000) :=
(br 138
(k 9 19 0x16698ecfe6919278491f16a6c122e2301c0b23390a4868511a9454195b85c46390068c2fa341c2506817fa3424765fb01a590c9e8215012034b1c90a7b1a8684a130b248546eb41687f20b698de8d2e030b40e3756a081a0311b9c6e761d8dc0612428651e66374bc7209039089aaac64137b04d9957ca1c92ca60fdb34063508948927b0969b5b3d8081ce5098573001f3003463b1bd989fe1d3902637179cb76ec111c872927b5fd8a22d4789cf60df617c85c4e362d2984c040e9649924d2132a12c5fe07c8240604ee8d34a90c06ab13168d10fdaad4c0d334d9c85aab72b985e2ff824b679304393b0b66607caf404131f0a0bc644617864769b3926c5a7f25b99570a0c8e88b29e897d325824370e9e8070aa88d6b44b1783a17a88d6b62c39209d97e01335429eb280824650be52e370387a0704856b54433c6da6153d4487a7276fe33c0f9729e8a50a8f6287cbe111be8f071fc045e6a4e16c067ac15f968133f9dd1f6614f281a1991f28f09558f2ca0109ca62d975f05f0a8379d1e123fe4be1eafecd6b4b37282e59898541ae5ad1b6906fb174b994350a8eeb695f40d8ec03362d3e8f62fcef6612d208924d22d00e3d947d288d492249f4bc4917b293eb6bc07299eca201c9f64e0484c6413bf81c927b166363b0e8cca812230449c3fd5ad81c06269a944f620a8c6e3b190040342a3eccf6e555a9b28851b1b8ec5e5780dedbc2d89cf65e2d9ec066c0103afc232545536fe47c8bc0b8f2d71)
(br 90
(k 8 18 0x4b8dc5aa3748feee168d42c7f0040e032d1ddbcab6553019cf07059f42d0113044ee130c8dc089dc65bd623f804b4a46501d2e0b0052e0705d3d5c2805159a90d3a01a658e0b3901395259a8e45ffc32ac0d3bb782677748170e7f00c589f937a2d627f370e453b943fe232b2d290d695ac2983f6fa950fa141f138041626349f664d6056fa1904bf9ac361addc121e8a8e40b2db70267a2d0e5ac7f038b4ea6529df85a150521de69c953e85207c9f4d6723e4cb4801434833b2aa134a7d58120d9f54e0cca6024e7a06ccebc9e6b0304d56392982c9599074ec1327e47f8b358080cbebb854ac2645414d69e6a1feacde35a5ad)
(br 150
(br 176
(k 9 19 0x34c6e639d8fe650d40e653b1782434b31ba9afc371dafd352e008252e47cb9c6e2f05e4e358f3325c7ad31a6555ead932a63513d387ad35fa3e4234b8941a120e424031e16258ca2f63b4c4c0492b1c46d30d13f28b0c81a950981fb0fa5848722d9b4341c2c061be409bd87afe6fd4bb84040d6980ce101099d8d836049eb4c4fc97cec5421b149ce6932cc1b51ce8a47ce70f86d1e2d0ad7966a35f85c6a92c746c77621da8c77058c98f1615350b451bb854d59cac3295a542a2f0686a5315995621697c2afe068546e8ce70d9d89a851aac556153d38416c70d8b6121e95436020d9dcb828a30169802157f25c0a8f91342a5f23e45f1683414ec0b19854cb1e035a6121be40d09994fe6fd4bb8404c7050a8db48a3ab1ece6012181cab69805332a1602aacc33497ceda6149a8a82a352ba5)
(br 188
(k 6 11 0x55125a60195254545180b4c4ba8c5eab734b3d0469f9598742a764f2547a299c8ec924f410f46e412b)
(k 9 20 0x85dd218920fd8cf7bab4b10a96dd5792594dd350244b04a4c328f1ad5d880273348d4560070b7b5319a146a8f15e28b67b01c2c66008241f22b23c1a69b1ab391341f9033e21fec7f9528a7764d1a091c9dea70cd7e0fcd88a4f7a52484a9e0f92747202e8c64ef27b4814d1350d5259c0ace49649677312420a5b74120a29a94466602a94926a5599c2e056910e8f0b858ecee05190642e07016128201119c8557c0bfc0cb29a446c314a494cda355f06a6539158f62b53a5d787eca51683227269a57c6913b3abcf78a11ed356a50351e120322d428a43f2136658ad3566d670bc564b6ed78f50c5f2789e2b1c82c260980e18be34b74329a4fb0aca40de19040f91aa690fc91f6af3994a4823d50053b159a8bc29671924cbed22f94d7e172d1a47f949ab09f91902f255183456960642616725fb7b0520fc9382a2b0d986e7626a8524ece7b0be1bc306f75a424af15816413903f24d3d926673de19cc4fb14848d209608a47b27dd580201405a7750c7c006c50b860f6c50bba0b8052c1e8c85c035e20b747a6a1d85c7099abc6a4b011b064ca85049463dd512d4c140e5414c333215528650d0a81c5e372a790a35b0e89c057e07d9e1a5f05390ec0c97cbc9ea5050ca3602920642f1b953ca685b8644f320a03090ec21b9a5492022687377a1cca36530d0185ee12d054b024365f9247472073ba09162d81432f612ad2beab3dac44e120d233a62d97872b13507096dd0d8145e17a4cab389723012a732073c8084995a50b6b)))
(k 9 18 0x952ca51d9490c734905aa5533c5a45c730644a3e0a1243f2290cc28be670280c220560a0d3f89fd17a9b3932f6a5290f6e611338642fcfaf07c5216c1a9a2243690be5637098540d1bf46a6905fa0ac64d29a22c50b53219348f82807da41f68113e4453a329a4329a0e948d80a87ba0f8821782e782967074d4325672068742fcf0085ea5174046d25ac0643a9607c8b7346a7b11eb62d2f31c5e07c92413068eb2872045ccd239a9cf62d4b1a85839cacd1cae959d19552c970e4527b73b726c8c921ff34e6708956cf69b1a45a9a26022c57f249ed1e96360225542394b07f01248bc66b67bef853d02d53016b6022f1ca9573a5290538e19cb832971e52eee65c36929c361d1a94e2d02e3c07dbf8fe7b548d808679344c040f90c83a767b650b62daf03e59a5e168bd0e7b853d7d1243e7ded))))

private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000000000100008404000000040000000000000000001, 0x155111100055d5048000010001000000000000000000) :=
(br 154
(k 9 19 0xf155a5d46494b166fabb0e5867d2ecb84c3eb8918724a0de76970d556974d4b669c69cffe2482cee3d82f169b710169653054ee2f9bb1b0ec4a0d8b8da3b169bdc409cd8b4de6dcd8f0d4f2332491639558822d578cc727e1851c92357b289287f6616a6c6a6d04c5bdeb6045ed060d834f6da0892449c74181fe3f86db45fe3d95f224a9cff22928dee687f90bfe39059edb43fca3cb67f2d04e6dc49b1f86c270fe1cd4610dd582547168a44e617b4d0109a29199fd462fd0524d19ad83ac3de16c669b521982277099e6cdca18422022d26f4819473c8cdc42154a444d29bb7b0f2198b2883080867c4665102fd5b29944ad0ca68b6330c945c5f71453563d844e20351dbd5625d687d5e8a9dc1b162935070db6a948fc0e96389f43f009c40e3fb4717c5e032268f366a394846a184327b2fe40e965356042193db9d6826950b67b1ab9d680a4c981506ad9fcf65313879932d9f9e20ff959a51730fcb651ab4d08fb49dd87fca06484a3860356c7e3fb02b5a5329ca614d424236bf909ff538c81ca29b564391c924b116f00e7d1f5ef3d1a1f924a60701d6d1f56134921b03c899e4d1f944b66e6f11044514d78a34ce2c240bc26320fcb04716d87f6668e015ccfa23f4fa42125f00426370658212c64fe1227ca3486ac1ef45aa4d0946a0c6a834fe5b038487fb575a2dbc49aad01306d3bc47f64d135375e009f89abe8e6a06c9fb010e95e6a0dd4b681dc2627cd7104888b6153d9683204d6d58338d39a9c22005cd1cda049cd4edbad8f11d7d2402bd9240347e8ef6fa8f12438b35caf6494747ed91f565f9365)
(k 9 21 0x65894b06d16730820d3701648bd360d8ec9b60b44da0941171761b7310824822a1368242730940ace094f1f4720b9ba76250bc141f8f92412133e8ec05cd3b8e10a24734e8759c12472224adc42124c20903809bc9e3691c962104bea542e4a1f6543b1d236385207db34860cbb4da7b7d0322304aa3617349950472a24aacf6cb5da569d1e11a8d1e3e9f8d8081ab391df41c5510891255184e54e413478272d8684c6c39550aa1d19068b6271c89be932330e8bcce510683a272a12163140d4b391d93c67218e67212470344b090023600bfd19c203698b65ca33b7d0bc12435661ff3780c6f0196d1ca8280689c8786ab0fb74248e0490c8fa6488423f07fda61f7319544148241f6cefa048097355a8524a3248741654333c9253c541ec5f21fe992ca21247084e476f700fd46aac7205b4c0a66c10740bd2123ab44a49e259958a4f49954105fe9b495248653935f4913a89d040a398844304c82a3639274e446daac64927d9509d3c5419fecefa6b4b5a10801448849455b29d6cd2419248fc491c8923905065b6b59c6d4d014060b83c9820d6d5b0c2143a504f962a388695178832d674982fd192907696670da52568b85e4105950155a726a3b4426ac11cd595a6da57d5f0842339804156ea7827dc8600c3a2e808ec5e73970ece627fa271c6d639cc5a65237d71))

private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000000000100008404000000010000000000000000001, 0x155111100055d5048000110041000000000000000000) :=
(br 138
(k 8 21 0x10e510927a5f2f25436494b9cc953e8b66100a3492d541e7c58193788d7a992d81a3d5ec5a89ccf614449410a8f827d9ea0e2e3cfb5a01fe231f5f0915e81629a7bcad169783203e6b42534064a6d130a884853513d8326f2f00c58a27d2696b881e90e54e2920bec1f969931241204be81d3e8342e4a39519222a3b14506b5d4091da3c3dd3b046a49192349649089341f204a98249451e7a1509009f5275a3e9742abeca1ecbe12714f)
(k 9 18 0x6524f0325d090a934064de6527d84837a584e2c2a25824dece52014346e191a854adcd45ac1b09895263b1dd040591358a2dd25829c2c3f23e00b39ec19538af74514b02a520560fbca8a2015443e5203f2513d8f9376c4d0f99e340584c9aa21f2f562678ddd036030c93544f609b3a5c8848465b1a9a4ca128342682070520d0984858329ec6d622f0d16828128f32812350b0256e2d3c54c140453118645256721cb04ce4b04a84a58f94b14a306c767b8e65c14db155104b0da3ca47c06e8d47dc725657944a6439ec7e198b0c25b6a8f86cce694994ac4d400eca6a2f5782c3ece1a8a28f292b07f15985623baf07ecd4a29a014f23514a8a74f7834efb5a328258a28c8f92d378546f0929027ca9df7149529848a644a704abd2669053a76d8494ec57d0247fa72906557f8c80e6504a9a5a88722f74446066fc529747d8849a58b1b5a0bebcd2ad15944b1289de0708c599434f8a4ca24d008bc5656a9e2be8de0758a4d22526a7a098f45e4f01def1b234bc19099d80d88e547cd64b83f67a12024768b4b0049e6acea10093fca84532b275a9201ce4391f60872921c9a8bf039a7664aa30085c46162a74b21848ec25b08b93d04650c86b3953050aca9ce2305e66a30501c5e09157d5f))

private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000000000100008404000040000000000000000000001, 0x155111100055d5048000110051000000000000000000) :=
(br 64
(k 9 20 0x3b85f4eed568fb46354660e964f0cdaa16ab4d65e01d1c3d4bbd27a6809fb1fe51f6af7d0fd9ea54691a5323a5321f91cec47c34261387d9b1f5a02b220fd91da422d6019254b1d8aac1431f1b6fa7a0130ff9cd0c7a39910547afb5a04d1e34985aa86733ed6ca8916939845acdc069ddcc6b0fd8e611151ad5a336da5d1a9a690fb784bb54fe360d2984c44ad4a9f47c1e83494cc7d06a34320744e32a93f89e78ba3302a54fa0684c4ed697990331b2509a648dcd5ec787f6f8641a6921b5bbc5848021f358349e8852a0e2f3b41fa11c501f4b67fd893cd4688b4e43d4b81b1647d687c24731ca54d43723c13ac43426b45afa561ca9c25cc96f341c9685a2b03f2e6d63e00ae64feb5ed899ad2644e1c87e4616aca886ad34a38f8eef33491dbc247f37e41a15ab76c9a1fe40ff35807e9fe40ff47d8f9a823638d4041b0a8246b5a2b7d0e49a0f81fa4fad159af159c06c9a022f672bcd22fc56d8ac56be9acd2c5314fa566a1183)
(k 9 20 0x4b6d9ca7a6704c1a6b08b95343e026871aaf064a6db3d0fec192e97f60146422533d8b0fc8bb412e335e06532104332191a40fd5e88c0c250197e8b348991732233744f9064c2136960a680eb1a71f1aab1c3258071a058161553ba96c4c2c4348f1307c2c25d18d9929c88327a0fd826e18f24d911f1eb984347ed83f6390d5914307ec722303e795ac07ea54131c81f31acf5a3881c760187e3fb3a2c6c3f81cf5d6411fe78081fb0f80b091c8da7a031113517220f901c00c2a3f0bfc958e17f63e832233b58f45b0b697226baf09134e205b39a8c8e26b128671cc89ac0c4d6d0cc3a25168c8125d130e273018ecf55a2a4627a9c0b02c0f932c68480a3953b68d430516121da187c231a538e446da33b360c67359114e398ddb82cce270f8d405ff1a1267419b46b235b3220d0c1f91a8e535ab43eda789a838d69e678cd940132c72031f56b395a4885b3c254d1c2b01f271358a656da030cebb1a46667391e90e4586ad07add2583e4049e6b01f204dc4e6ad4893d3472da0593d96ad3547c5023099cdc4964d6d0269a6d25b280e89a4496536dc504abf1d05f633d4d32da489c44170898853404431e8d43d0ab883a050ab39da384e87f68e6914e2fb238e4d45ecf5a0c95891130c8ac1f3fd68a945844e6261915826018fd687f4253b8ad5a034b097d))

private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000000000100008404000001000000000000000000001, 0x155111100455d5048000150051000000000000000000) :=
(br 104
(k 6 13 0xaf0e43971f11ad9c251b8724735b39c422770e4f6112315a9b9126c3626cf7bce4f626024c8d6ce7899cdb9e094ee5b1b1044c047b1cb29d8e26b4f1cc8e7193)
(br 64
(k 8 16 0x5c4febe834c885b2c728e2e97c8e151cb59bc73799f4be6d2f27ab42c5a6452a255f40a34a3c26375a17c5f25611850f320fe4da0b5b1f14e8f360997c05afa6c268e776b0117b2a470074b09cd28e2fdc512ec4b1036b41fa2398afa9517c1a6451d5a6ff03f664ad345cdac3ece9a00d1e771cb59ec5e86c0ca3458e70d8f819ceee8f06c55f6b4ac58876e758ded68bc0e730bd35c88221fb4b609825f07eec5343fb3d064d21584cbe251d99eb41dd2a1605ad1a4a34b904057d622f23c2a27ec9a7753d895be80746ccc767b7d3989f911ec2873d82736694b0668f7d07eac404019a6b40eb1178f60d179bc9a0773473d93)
(k 9 21 0x2545e51a5e040bf423334e102a173db4485d0292802463b04fb0141392fec128ec82893913427d9c4e46e9287f4461501c08ce23315123b11a6b981fd9d1f3d84b2504c36b3d9c6d17f9c8093c33b99dd78031197f6727bb101b0a88d165e9a1fe8ec4d118c74df70108c7600a09a4e467a08ec00a084c46339da680a720082c017b88c5e3b99935f03646008bc232e0a9db8beb2d1c560085e4a03368acbe17c14111d97c0e820b05e0767578441fe9c5621b80c16ce3e58b4e581b3984d9c00685d626be00e16cb029c47c444603814c539b38c81f8139846bd340fc261b84c7dcd34727158bda3b58cb471625f47393d89b913692a6d01af0d3222ccde03af34a380e4701fbaf0181db4d2fa1dc1b22130083f669f1710bcaf0087e26230cb69a417a0e710081f622c107e9368b1f81a134d8fc06bd1d34658ccdee67d9320c732bd343358934cf26815ccbe03931c8f61509b8a3b28a6567a0e6d6150697c7a7d1c859dc773b0cb6725be9ad2a391b4963301a4cf63e8692f320a131ac4a07e44467309ace4b7d0d0963c06131b09a1eebd26b117fb980c0946c7b3489a44134894ebd2df413393d010363b0512cf4029d8a8157d00719bdc9abd62033d47651cc1fe43fe5b038f2c22ff48cee23d844fb45b24f2a6054067b230df9651d9e54e9df432564fad)))

private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000000000100008404000000000000000000000000001, 0x155111100455d5048000151051000000000000000000) :=
(br 104
(k 9 21 0x1ff995798794334ece7b34a340b88c3b0b04c4602ce37487035e4ebd8fbcc34ede2942c51136c0fe92cb70fcca26ef0c9a55e867b1f21c32690bef140907c3f222004014327829075a2f10c8a50c7d5ef707db380684d1c6c5e1527c0b6b5869cd4e99c1067586393d8961cb39324f690fe8724bf3811f020c0e18748edd6700684c0604e43fa096bad02c3223c342e391f1e30267af002168e44b04378d8155e861183619056d0011b0a82d9c7e09ad03e96ad7b6b02a2dc261a06c0b5a3b8b982f368f8258205434433688b988272be0323ece4c86452d69304e1c93c6c521966402613a8ff2f15f1f0533219398e46932896a3358ec0b171950464291c804618685dcc6c208e70c8c7d9cc1afad95334e610cf6e2094714ab4110271e334b138367f95e82261064cd1e272f04d788f262d8b44fd0af71cd470bf55a73653d)
(br 176
(k 9 20 0xa9438587a073027a716906c4616c89cd9c043360d94011b866a5dca830169578be0704191b8943a2f9100173111792e230a8fb8bd85e050045d0d854bc9412864222d6705a99672584405044608c02361c86c5e1503cbb8819290042ed2110ce1ff0471c894a854011707411182901975f0c28f0a7dea92faf0071bef0c819257086f34010369701731541a5789865352cc768891258da5dcdc444e50dfb8a290979a83097de0fb3bd8e299101693d6d2bc3e2bc9d1cca03a9c3eb1032bcbeda3d803951f4b0045e9151897d3150bc023631d2e020acf5a0690d1f8b4290c8d201f1911df5e112a5a41f6daad3d0187c3281dec05bd86dee8e890fb981978e28a55b2a0bc0adab10a42d86fb8532a1934bc48e23a4432691483eeb58ace01c0c961494e6507a4e8e4b7bad338050ad6b6c9816398b64756864a59c67148343cf39dc1ccad2149eaf82f03874442a444d28f5b0ce287a0b0860b3986c040e061d098551dc4ec290321b1540a1b139b962763ef6672b10e190b89ca4b10a665693f8dffb68f831b63b41d8a447206c167b09caa0c0b439ecca8fdb6936d3a5f07e825cab48ad224f9184a65f03e425638063653b1291ba7329671f09)
(br 174
(k 9 20 0x1a40ab38f49d0e160f604c767088ec4a1b0f436a15491a1c04008d88d3c670013d030cc1a2693ec52104a5aa83118898d1483ed9c7d82f308b487ac107243094761511b9b38f80cb9b380a7b161cc463f3a6e12031c043a3e19019cb39488f01086d201d6f45e2c710c2e39449054c4612b1c64008bc064687c064a15638d8010d0585d4c1c8093c7e8219816700700a646c46194d1c8028dc38fc6b2d0e486153b118659dcc4f2d80a415309464473a8e08c36190cc46194d4703400d4c468e2901693d6d0823b0168622c2a36231fd865cd1ce91f89c6101686c3832fca6990988e4cedc7948f8611281c3223098fc684e5b1509628671e87a06d32587d1c7272886951c81a8f098092c1fcec18f80205031e8480040a3f2a3d09369d93da6b41040a033980103dd05f60d8140ce6961046c4e23518524a37391f1e83f0612670ce2599c36723d010270c94abda54e3482e0623568fc4120c52cf199288c2b023e0581d5ae6029cc27ec2e3e6b811eed84a3d8857835853258b4cdc2a231f0a5920357827251f8b20c1658a0c8e391e9ae3c068a6134c8cc2c0a3e975a0a60d6211052090b40706694b022e732b10f5623a8e0e00558a5948668f091f36844136785b368587a552e9b42e964a2301ff256383a23cf0b8da3978190485797868546c468ee208b3412391cc7a0242c1c1306c54bd1c0a8bd1dc4ec1cd1d866d054f7b)
(k 9 22 0x3394c22a9438583ac40a4f4719405b997d1acec110627eaf99da55e01d0ee60b2f8881f99435628e17d9c1603f616d2735a120be5d0102a381d178345a0a1905a020e8c9e504ba02805478561c5ab617c3a771c9591c64a59c17ec3732b0c960fb0aa9b1f5f471ca755ac56902206c35cc16edd082273050ea3881013282953b9b39cd7b682900cd2152e75e9b820588a3802005cd1d8a4f1cb686db697a051b4440514d4932130cb2a3b9ac47c56f600e7b730e44f9c146d88020b005cd1a22024442a53412e6537baf0051cd8a84578211deebd1b5a23c238a552e6035e2b0778bfc041311865cf35860661973ef19445b6d5e02e6a115e130cb9a6a5a388b680913a6c1683c15695a7795411654b6d693d011578af34f53a01816c269c3e1a034303e0e4f00487050cb691a12ce068072780d056d2e83ed9c12d25782c2fd0f83e5a2782c0dec0092c0180b98882988c32e7b625c776e27f8360532803531184c05cc442590c27fd7e6b4b681a40c446fd0117c69ea3b885324da41c5e7b1e8ac348645652159e9c803656062fb11f34a4c179968c5f2320866104464e2f30b54a5833a58b54b16aaf8a4bf04c2ea30691a8f14af9678616dd0185413985aa1a151b06e03190d828f84f47e1e08d547c68a40b0068c2a0e9d87f9411f4369090292094d46230d84123e4360147c69eda47c24e40fc8e40a09b74e6520342c2a0508f1911858540abe1b1042a258042d0e359c2b6dad95))))

private theorem closed0_35 : ClosedState 0 238 (0x200000000000000100000000000008405000000000000000000000000001, 0x155111101055d5048000000000000000000000000000) :=
(br 144
(br 100
(k 8 19 0x6dc4042bca410ff0c05805359ae5891c81b12c4d5c251d0b48d2e35843252aa5816e2074aa5d4b70aa4e2454b8d8091e29c526aa91b035af4d38a0dac0fed2ce2ae232f02c5e1511a3c7e47808ae232d0bd8cec01e447f21d2a9c4011dab4010b0d88caf761e7a00497ca0fd81fb3a02c0aaf30dcdc64c071040fb01358d63586a5c26359ed79273a6501b010d09a5c1e9e6bc7ed60085dc46b63bb06c0b1f9047aaf4d49e18360db585c3e044c8b6e73fe780b4c66152b4aa161684a050a98c5f6e910040e2d0a8fab802390882c05008027a0b4b130fc262a894165e0702c660ce0c3f4b02c7a3fb743cd0c613038f8f47f702459f)
(br 150
(k 7 15 0x8022f0b0b613016983eca2ce1759c0ad6009ac5f2e5f1d81b0b808ec5e1d1c2370d8081446358ec1e512441f63a02e3c262d176702c86078eacf6e21c32d124b38ccd64fdccf1981401034740a0fb15c0a33730040a3fb390022f914285426579a8ec7e7a10c0466748f4b2850b9f)
(br 162
(k 8 15 0x5b2ffc5401018dc0a0086854596301c1a26ba769742615c90151285838155ded0042fd3858684c1ffd0ebe6b41552281b8373c660a4503cae0d208080e5d00807531996cb203b4ab8bc2ce46f85c0e67a0a1886179984a1a0a3455d4e1b8e48263688355441068647e00cbeaa591fa1a58580207839042e260dfa02d30a80d553c8cc4a0a19c8f955064c6ae590b07d8868705854030b8555d93224581044ba0303c11069fc0eba55010255d2a809788c26453d)
(br 167
(k 6 11 0x274390f398339c87854872203622022f0382f11038fe4f41317006ce15c94c67a2b86f91ce883ff2202af8e88621af88682070be434b1d55004261d23)
(k 9 18 0x70abca23d7785caa052ea5c264b25307da08a67a5d06fb59928d63d412e8fe73c2a9ce5cea670b871398525e642c67578e43512f083a4d3d2e83712f7a4d841fb58b88c4b971b10e17059cd8e371184c541325c34c70b005cc6c5d0a8742581074167200a1912234191174020b208ae3fe9b81157018baaa0455c0686231b4b87f2e82c2a4a231d3d15e864d0861fc8989402ba06d5434430947a3682d60e12974161b288fe1d0d62c260e009a4fe3f034ae6aca359023a428087e871b0044c3fdaddbad13cb1c3a16b885b396e1d194e21d251b93217099140a388d4191f9a59c0f9fa61ea7522730b0137f4b8063ace19c04ae0b668386aca36721e4ba74c711a5d3a724c80a1f9cd374c29a0e787221c4ad243874fd9c3492836bc6dac1b0e83543a687fe430505e76440a8347427fadc6a3f45898aea62bc2836467a2a859780b50c488c7a1eb58021842c260e230150e7931b24461d990cc0e65338b4d36931c9a080a414288c032e0e82c1e0522804dc3d2dcb2171e94c166487526b72f6f8020e55410bdbe0197435f0d61bd1074ae25358d60b13d314451af338a2aa0b84a413d0b0fe1a0e8dc826747f80e67d163e78034c838ce911ebf98c4d611b010261d514287c8530b55169a018b41a170a9a23a0e8b42c25018b426d6ce0643acfde4ca5c571181f26b6700de8781e896058c96071698419a910107f88c2a1a17692f0f444858f43c4cb08b4b269b4932c6823381dbe0f00cb8170f3a80401a1375f00e6a33308b4b66303d86d2979329)))))
(k 6 13 0x19e3317d8a43f64d2dc1f2cd2be4ca20d8ca2df50b4d23f2b9dc0a1d0f004ee3a8b81c3a7651bb528434a9d45d790102eba0fa39f))

private theorem closed0_36 : ClosedState 0 238 (0x200000000000000100040000000008404000000000000000000000000001, 0x155111141055d5049000000000000000000000000000) :=
(br 100
(k 9 18 0xf50fe46295528650a1d06fd4b974050c7a9fd4af20144d860d01914ba2ea182c5c0345c152a2501854ec05875eb86db2335848172b8583d4b4c898150b0184c65520f8a7264d3486237e87f7a072e8e2594b8feb32b965764eb7229ec2843199e814d6c905d4808573f03fc2eb12b42c3d0b82aae4a1e95c8ca939aec162c8b382129647c113133cfd0dacbc00d38bcd301ab9fc1d3fb4d621be4195480cd60e2f0b07cb20335989c878f21f8ce15521f859521d2d8f4326a96c4c1c3483c4cbc008bf34343587d92b20e8040a6e09c0e0b23e614321e453181470331f5ba380b17029142f0282c3c8896c7e2d0180802761711a3d4809148440fd1f1e837c915aa263f08a38c89330af47eef19a3824498ec0fd47048331f9e51c123eb1595293832790f9021954e683f620599ab12d8985427d4ac05078f4160f8c42d208179c0f198fd5c0894cb23ed6a9011928e0595c020617e5d6012edd9ac9d014bf201a3001c907a3d48ae230245c316b272b63)
(br 92
(k 7 13 0x114b2521b9150c0f2c8b20f9d6195832310c7043161a7456875a6b04a0d1fec6e3f1150c564408eccb242b11d4635a2295bea0bb1e1ca9a464aea5416450a986cb4a829c107592540183a550ab26323348e91387545823183e74acd61d6031390f0f04d249ad09)
(br 104
(k 5 11 0x2a34b0c0a873863d27ea148756db21358593380401334347)
(br 96
(k 7 13 0x8f93f0e8acae6b0aa2b109683580a08ac2b920cc05226e8e0b4332b80816011e878ae428f4221974b60b408f4432b82c3fb0aeba41739ba383330864a66e2ec5849ac6b0b8fcb21e8665403fd46524311c7a198b2d0cc6ff05cd64e0b80a8c326e560057a791f8651d46690f0322c8605f9c3758f6546e560fab)
(br 196
(k 8 18 0x5107cce873f4280747c032eaa28a141d2c95f242583494dc8aba0f9a4a22b85c4c0b128b4d2131d83914546b2a81701c9004b46e2ab491504148cca66e12ca41d0b88c58b428999e4b6bb0b6ba3a169f809086126a0d56a73f8f8b4132d8b50e1fc9d0e3ef5591f8224211d0e1bbc8fbd407ee0b583a2a5600b34d29528914592391574f40fcf26fc8bf3823f8cc7d0e317aac802238abd5445d3bc29a41d808ac5d21c06dc8a7b5a060747eab418b9dc8a4591544176907c425125854d6560ac1620c143a2b3bc307e3e03693d5b62b9dad09)
(k 9 20 0x852881fb2899c7c0f8dcd2455d0a213976d67f671d228d279010748a0b570f05c439558252622e83c021633e9a0826010e416b104aba158b372280b948e42feb089a7e450cc28260103a8ac43c0101d624e19338014d1fa8b480a494f2450082c9c7c3381c7402a21f91466073f8a4c566040174e312743866a2027a2ce2c471e96d643d1d88cb2220f4aa0b169185ce48b2286f902ce47a95591e4165d1e8887a7e2d0f4bab61f914b69519a88a23116a9cfe114f4bab629ab01210b382084a5623e6483d62f2238f4424a8fccd620a92c0facac45c7ab611d83922933ac5e6a41e4b62ff948f80f0a41fa8e3f8fa9d646214d89d267b0de4662585d86b6ce4e17f4723baccdc5a8b044871f60878c8873fad8b61d7499cb2c1270f5162d190f21919d9ba413bc8643ec7d4ac17f4d23f2ac8a28999e80829baa1c332dfaa9ca48726a9deab20cd59587a0f5a060f24e2989d5362525900629b1ab4187907aaec4b28316c4e33ea1e91445115dc4657c35102c46450741ed89fc8c2f571301446451e8a83d42bf85458958e87a8a1ce328a27690335d693a118645d16567022bc90a47b2b860a9747a950b24f93908a950597567b4561fd12a2b174b03e87e938b30a2cc3a32a3ea1648a23598ef420cc9f24b3047a3206f151182b211bf89f9195b1832a373f0ef16c3562c91f306692109))))))

private theorem closed0_37 : ClosedState 0 238 (0x200000000000000100000001000008404010000000000000000000000001, 0x155511141055d5049000000000000000000000000000) :=
(br 142
(k 9 20 0xff1d876f20b0a4b40ba28a84ff078540141036ae556b3f0661607f827f809fb180a078988d52193bc0e161b88c1fe0638964072303230875266a712a8781e46760785c4679410e15bb289c161e415681912873a1bfc1ac6e2653655930bc4016315203dd98de64314ac8fed9a830866305f91f98d3f6f11fdac94ed531c188657319ac98e90fec9a29a71a889e8c6328fc6a63590bfa22cd18f042d0b4169fb1f9e40f148b8f83d0190c1f6b0ba086c77a21f8b2c72662031c93f1f19247e9c4559d118f8c4441329c2cc607f85ff00ab4fc11a0cec1e182e230080c3281b0cf4622288c398bfe3ebb891e83d032282c87be8208c52cdc102c8a010040d3a431f00cc2626f021c23631018b4f4030ffc3c41c70361ec7370f3e61b8d48a0b3ca0b1c5cc9568b46e1a9e4748c3f00e2f13168c41aa3c1c7fa189480eb23e1b9647a0f1840ff2d1fe0881188f8b61fc1bd6b0bf2eb138ed353bd543a30c78085c1d233baf06ff1145c3c7a0eb0c8c821a8ae05bd038af2611f59d87137c0bde81cdc83023e3d6bb1)
(br 62
(k 8 17 0x62632280c3ff19ad2433283d741bf462960f1d01026030d80b846e9710b9a03149d82ff52cfc3c0e1383f96190ddf0a5aae334ec520709dd861272995c5a130383619c08088a570c4040e760d8b42a312f23037c9281b97c30192e2d4312e2d019e9bf40446006022f0e9e814ec0d80895a60b1787806c5a9602033d0f8382f230b81ec6b461802c31f73000b4e69640c01078bd8c450082cb4f40105c6c013707d924b0203c5e0785128b4060380407035e15c3a19429ebb43e1747e750c2f4c80d02071e8d6c5c4031292e171183d5f3acd89)
(k 9 20 0x238935506110c822db116e917d8a507e6438505d011baf0035e65349b619066152223ca7a06c4a0186d2e629d011d81be40627fa5c045e4a3b430780f6f8de9c07058fcec1fc90c1d3b0d9042a9744b4ed204ff8521929cc6fd104ffe19bf8b2cd2d83c6cdf2188765d4bc2e18080df23f9218be14e64a06f92ac29cc94eccf1be46fb2a96ab9e8253d0185c1eac55cbe443c98c4a586a7901886130ea148201aa8aa5d1b0103406250d8ccaf0d8cd348c1d2ba647fd08c865f230222cd20f794620334aca0e9c00aa894165b1a80b07dd81624c303e27944898db7ca2f1a9e802d4b990c27548361f0205e5d05adc08f81073dc2020b0289844d6bc1e804e66a1f02c5e65028047905e180e04c535ac3d05ad6031cc064a160d65d709e8d873259e8b4f32e3c9b83e3d21a643ff2507a4e7316aa442c08f41c2c0483169a55e1f2f0544600c8fd70dd8940a0d90c0416070ea44230e979e81f6760fe416173580173231698c2a17404ca3344416913d2047b5e89030e4163ff0f1cc0e2f214e6f74b0fce85a5323e0dca01c5ea6ef1f1a839a799b171)))

private theorem closed0_38 : ClosedState 0 238 (0x200000000000100100000001000008404000000000000000000000000001, 0x155511141055d5049010000000000000000000000000) :=
(br 104
(k 4 7 0xce6b0d60d671e8ec3d9383)
(br 62
(k 7 14 0x214821653f6833087d0a3647c99c0c671081b3f338ac26026a108dfabb63045233382567012c9ab343d850c2062c87f66a4209a31810117b1948ad0717a81250f4ece71ecb84a3d1b0143)
(br 96
(k 6 9 0x431d89f621398bc07ef834df4b85e52f33d194f22922908ae1f05d3dd10103002a22f0c4d4061a9644517e9e8234b8d8942337214d81)
(br 42
(k 6 12 0x8c1b1fa88217f1f18b0481038258117dc28560b6701f6511e85fe45488843f458445615b3a68811f03ec7a21102a2214d1fe90e0c23cac0eaf1f10842818529)
(k 9 20 0x1948a0c994fc072c9acc4bf03898361a6a1a8b406330fca2bd058c23f330d614043840d44ba851a88421709db28425f762b8bc3f989443c0f3991fa208973e442b944d4f4008021e653f9a80dac0f5689f6089e8022f328f4d4330dac83607cb5ddfb80dcf2ff5e51114ca27310021e3732944fcd45157ac859650e8018322cd6bc0f9179e864e9928364b988dc04352f218101f605854845e6f816022f01d2e2f01a0cb2d70312298fe57011181159496570e9a97406023f804260d1648a52396b0551bf5669617c8095c3c2a0024e1e06e4918d87faf1480d6273004c11a84cb2aa0bf6d64180c4878f20ed88040115d35548c04c13d3350189fed65d02f9069aac48c6c01004aa475a085ee1d204365729231537044011fe432cf198543fc9f9aa0c014180d64552e8048a198e81fa605df94a080f1d2284c451505a1e1a80c555c570e83a21353be0c0f1b230f42fd4187c09bf984d4272c806752c9fcd4c43551013b2b1be6b37178ec36699285a2703ec9a832b5ee06ab534d42c168ec4e75034b9ac158f84a9735a04fe9a291fd066b30879a86207c891269a94a881ffc4656070ae733a07d9ad681fcb24d47239d6c280b381ba45042097406ce0fb1eb58011780d9c0d3d0a8d82910a64045e15a6e310180b3cb8034635a65350180802264a4b8545e0dc8a6a036b1e8376b2b00413c901b3c081fc8a8952e1d2a82b1eab805a207017c9e9599cdf255ad3b43)))))

private theorem closed0_39 : ClosedState 0 238 (0x200000000000000100000001000008404000000000000000000000000001, 0x1000155511141055d5049010000000000000000000000000) :=
(br 204
(k 8 16 0xa24eb8cb8a27a411443e2887c1c5e816b1143d359580ff808adc43d0a95d2f262f6319d24393f99c551cb2784930f5267105cb85c46671b002e1698765c2a008316b1e858d838caad0f99cad291c9598e973f8422b259490d9237d874ba008ac5c2fe8f48a690f4565267231943a456b1ca0810844a24e7a2f47362af0f444ac2b1a4567f4d712587a31ac4ac2f2601f63971670ac224b3387ae286158e83aad073b03)
(br 104
(k 6 9 0x15ace25f24314b0dcc60d1ac411b1318808499ea755caa762b884210e8b8ae3d930f52c3f0fcce5ff1a41a1b130105c3a553b8343)
(br 196
(k 9 22 0x2a4e97d305b19a5e1432ba1509b8a447aad083023d5684c05818d42ae20eefbc9a61b05f9213387454068c40639219719c2c9adf84d045c3d6f816134b8f4428f3557013594b04bad38ae90442052b47a0f427fa6a5a04426a621a80c4ff10a059a0d26a033d10c985ace52631055a264a0328e9752cd4c60334914f419cdf23ff9a974075a3603159255d34917844092c1b7100b2e9ab3d6a4494dc25c49744099c1fe3179c884c5c03ec2f93d4498d322d86c873d4485a42961b8d26a4b1a4f53b021e8845787cd45f6317298e4c1b41b38598900f2453551693a511eb1b8cb808314b02d6e4525801b7fc6fb3789648b9582d2292a64ae3c5443e28b3ac87f439a52d5a670ae7a2637319a86a3d0f4061edba084b51578a2af004fc2263350199cdcac159a80c0d018ac35018af240b068acde040983503098583482ce12c2caf020584c1a5d0107d80b09994d26a0d1680cf41c53844aca21bb84994b8ac7f07f8081601070022b029752c8a653d35316b002210b928e120b29e85407d85fa912c8566531014560ac7cc725ac1652cc4ce6938a747b2e489220fb0d24a15214e85a6d87d9d64c63d6683261af832f17e2a1d5689a1b2991e2d31c982227568c63aca058380a1d31979e82b4aeaf25353d33bb4c64fb0f43dad31a4caa62015067a919d0027a9d0f40c3a5571056ab9a80301af0886aa2633d18c2e03152b3b)
(br 116
(br 167
(k 7 13 0xf534726708a153d059385c63b746fb3d0a85c375b86758dbb1f743cac271581402804ac96535a070533d0a8882a4e4b002564bad035139586c048a0b0f0792b731cbb496274102c1d540bf656390a4722b1b2dc6e1594c78f2290cab879044202cb8e815cf038b2004425652075339cbd29964acc41b164ac0e439e40e9a297f04e114b8080fb1d6723)
(k 9 18 0x4010384a7a218301c0b1986c420585a423d97012bb88310d83602171de3534c1ab87817894103a37c8799a1fea0d5ec7012bb8b386709cc62e9b86c047f308b879585110b8a4410875742b0206e7f85189a55aba02009c45656b54ad8505fab2113101463328095c2ee6008fcae710357a2ffd6a89d2691d30a099e545c456af670f003c2250b86f1c216f8911fcc4361317017b82e5615e38057f07f3321d087313c809587a08b22d0387f2107945c4199c407de5c59318ae2b13056ca07190420ead00d784e623483101af933d4d0690c98ea78781af002252730964854b3101f62cc0844c642ad004f4084730a690707f855b2998c16318d8c40734792c8b58e0f0790f1eab49c5a5b012b12e669ea74056275570ac27438d4a63301214c2353483c985ff81d618505cc26ab10f095622ac71621eae1847cad9ca40da5c0689d34566609d0e5d411b84a71158dcccb79718de8082745198820209d14029aca158cc158094c98253886c560f9745665354b80b3862331592e362e9fc4ff1587a3107fa1c870b99a6856330d8c4a41c15a4cc43756944cc0f158dd9c81158c40ff0fe6e250d904e59443ab4accf623a09f9ca6310ef2b499a894f20cc52569303fcf2b26e15934b41b450dc8201cccfe9aca4246044141602ac462670f82cc91b2b0d41c04d9c56c107d6306630f1446fb650c56474070ac0e07cb04f4b2168340ea2310bf2791a4ca1111bbc622b275483f0f51674d03c2b0b1e40e7a1683ec42c44e6103e47c22592b66988408fecb2159381e223ece520d8c41b4d456b))
(k 9 18 0x9040a33ab47a012b0ae56408ac043d159da685617e53201cac049900a2a6856520081c7e72004ea174de04071fc0e9aad27d9586d4416c0532fed103801d34724fb2b0da886b11958bc0e0181af00f1cb58042ee20074d1cab815ccac1ccac4e0f1934e7b381e81102c52b0b94d881d07179942b0d8086e41e12fc013489f3c8cf45707f21b3382b117f34ac482e66b004d62887d5d624fb03f9370d80483021ac46560f009efb8f71e80f34c09cc7a9a396b0b13082738591534008bf29a115ac2e0f2911958d63b0b88ce438476171f1bfcaec40726e412b1d9a48c1b1ccb908422f14c9b183634904420f4e4ce660b971a4375a2b07f5e03a899c3c1b058ac4bf9878b86eaf3a8bccead0827a5533809148c342b588a40fb089132ec71e80be40f81568e8ad9c1b97e562f4d21204435e2095cf48a4613452e10d834adbe9717816b1228ac3c5c2b118f4115cc523d2b0380fb27571a48457173b15)))))

private theorem closed0_40 : ClosedState 0 238 (0x200000000000000100000000000008404000000000000000000000000001, 0x155511151055d5049000000000000000000000000000) :=
(br 116
(br 150
(br 158
(k 6 9 0xa096b2a202fa80a0f39a54d4245d0702735f52582a4b2ad221e0e3a0b1270ff70390cc151a5)
(br 174
(k 8 20 0x74362f4fc4e690f41404ea0e80436429441442588840a1a0083fac85289cc4233042377617e9a806c66024502aca0c3f210846107e80a321b1184cd5578202d88230284c0382a27a0ccf5a607d87ce6b10f217d3758f4146382914023d1b34c3b075fd323627ee07827e73b150902889cc43c369a1ffa1e251ccf78e128ecdf212754b06a1a98a14a2730f3d9860793ec569402b2d7607528db4c2a3d43)
(br 94
(k 7 15 0x176091fc9cf62999808fe57052025704d18fe57970502e0a708669909258142889e54f72e020684c0a76360481f2af31cf41c12b847602ee035a627091f9dc0e2a228340914cfe2d0707b1e650d0bfa1b3f8b23d094793808143c808b87817128481c1b4c8cc0574b1a5)
(br 92
(k 7 11 0x165ea1581de2092ac9a85c3431654ea2478f23afbfa944c4f5b105456c12885928e0824099342a1ac4d47514e4335609ea8f5383e48417e4862b271e5848f1aba81f262139fc298ecdfe6ac104d89ea21cd29)
(br 212
(k 8 17 0x16e008285c010285e542a0b8647a133b83e0b804d4ae56153731c7b5897a7ff9a8781a949e9fec3d0281e260b27b4287c7ac5da532a13fc967904cf207d814d43567a54f43d0be38fe41e808740a3b814ad540be4042e860288426b1115dcae2a761e90e078f442122e2a9ec4e510be455598dc3c040780b1c1c170092a3d2715c028a05f97f4c809140a130a83a271e8055f840bc3e42f9138550acd0990805077dc8a130f1e8849fe76361d96e17c8dc3c66008748a1a04cf2760f150768a2b3baa817953c8fe7b010b256652b89d3264809091409cacca420f2293fc6c8caf0e8840a1a83c96af6fc84e1930948b2b11f87aa29a0146e552e95c04cc57118350f49dfc044a80838d8540da54523d0106c12073b4397)
(br 98
(k 7 16 0xa68a0c8e81402a5c5c234e9ec7a511fc53ea1e03f52c2414cc3d2af5588cb6c743948ca6aabc7a361bfd5e11939bfa83e19af462a77a87f91f2907fa17e8a6acd4233b8362f465601e8ab30685c455983c6c4c2b3d83414028680a97bd024567e3a7605e8c4a1575)
(br 90
(k 7 14 0x5701698797ac284c32a36380209975d09454070ae2535608042446360084c462b80424f4008490c972b874142601a4309848040f9e1f1b0240a2a7607c6a1201fa230917d8ae091561fb1bfcd55e85f50f)
(br 78
(k 7 13 0x30c5fd1a8080265052e82287928981a0fe41a06929ea179763808130d559ec0a173bf70140e21430cbb636e54fe299641fa73559a83fb2912e4b0d72d752a0501a073b15216681f21abd42543c109)
(br 84
(k 9 16 0x254e9cc3f929088c2da8d742dfa82414040424a090de9805742a0e074140da548a0509153b0ca310091e7700838020711654624e7a86c9607e8c45c7c3c171f80417c8641fa0fcb382ab14852191f5b0655665419646aa0c5232273082e19091f0f042f2774a8a83aa32ce3821008d81e01b34a8c2592d8b9195826450ac0a131932bd42b65856ed097ace9cc3fb54d547d8cd580ac21f81fa6105e5c2a15d08014b848a41f609424caed008aef413864ca592b2321930c21204c260c0c266126ff45a9c1fa22da25607329880907e987c40759165de8b5e8360fd11fd886290c82413994acc47a848c40fd4ff97a8b5585c0e0bf70c7f61fb004fe1484c32308647eafb05fa2bbd05c760107d9064612a7025d23f4381d64014510d56caf5933d03fd03f5923b17d8175b5088cf52988de40c87fd47fa5614c5f607ed2c3d05e8cac2c995fc7e19934317aca3fabaf)
(k 8 18 0x6085609298132a14894c48302e7927228642b7741b540115988ca296ac98320b9a7a12a4c12839df50564dc17a8ea93056f2750489a643f8144cb6ef09daa074396ccf043c88466452731d4627cb6caca47c621dfe2b268262314938427e09bbda28365c10fe9309f53d4c4f56453ce94e5b590053c91597d4c442064f53104223ef5911e3fb13c107ecf507c9e83e17f824311fd81f29329ab009c5c6d46563f590ff42b0ea565218d38f84e8f211dc51ae8145b3d91ea723d3f2215d029bf4041e8846c87a32bf5004ee79038231b0ae8c4a62ca2c842050e81c2bea1e50e05590360205b31f8741194cf4524256108140e96763fa2d4e02b277b18faa9b543d43c78fc649e69c3f59650faf))))))))))
(k 7 16 0xcac71460a7fd1b84677009e8552e882df1b03f90ab7c8eec515909431415dbac861b011155e3fe804350481c5245970990e631fa2ede543f1bfd2e01dfc9cc62e88d2a1b5d96514256f8ac77166e3848a023b5b8dc4e04d4dbe271b9181b1d9bb7c3b195765077ea59862ab29ac9198cb4f485da85))
(br 150
(k 9 22 0xb34abd85c42e16383c6c7304ff735ba543cec1700e023db84b6653c8df24510e9954f47786698a4014a878ffc15cedc279258070e8c3d0583c0f32817334a4632dc20d82ce42f0083e56edac3b199463d1b03666615d9a8c20b7b07a5c2b01c6119835072daa9e8d96e550ffc3c3d0f637e676309ec6a4283cb808564507a3a453382c0d80914160095dd9a9ea850e8d5ec8cf500b586817009247c7a009f846010d3580b0092699029f8f9acd4119a83fac707fc1e01c3caa0200b58ec9515a140fe805ec421fed0a5106cf45bc71082f2e6b353f0ec3a010ed8e0f1e9e65b0382c8cce6a1b766e01f607159ab0da601f61ff8e9145b05e36792bd5834ac8c11484ae0501c4ef2673504c4291085e4572d958260e3c95c0f560d06a51149589e970c13bc815ececb103eedac543317834aa5d58854eb2a82fa62f358193c8fe58e42c7f3c9ac161e8fccd2e020f49fe7308f3d4b80aff5920f94854009e85c4e540082e3c2a0d45250040ff8db4c26064d52213244d2350084c842c7e108748f90d08454058160d1c80874d5eace16e2e010b09856540106a6e4b129f8540506c04f6250da306e47ebac4c1a2529456073c89454ec0ffe07738086854af2e1a8a59a5280a6a695104c1a1b0a82e1567956b43)
(k 8 14 0x254021d9a459772308c02ba2ab8423413180e3bac8fc8af36908d94231b08c23414b86e545b03247766501fb57bfb05641d23f5e61711a5e56af0c8f558ecee23154ba8a15f6774525a0d64548a42602068024511982b32e13ab95a100446771b8023b118deac17118b23bc7d58c30632914ec35411dcdc846508c02e6c611bd816c026a114261b809ad0a89edcdac86ed2b)))

private theorem closed0_41 : ClosedState 0 238 (0x200000000000000000000040000008404000000000000000000000000001, 0x1155111101055d5048000000000000000000000000000) :=
(br 188
(k 8 16 0x3cba4303d45622b0ea4eb75907446e7b939c5d573274ce7cb05f0966e141248577085b6815b98e69f1b6ef8566384835e5135830d43506e28c406c2493d0be13d13a9945e070e86a6d39219a60106223019711416822f55003811d5d9ce1d099653eeb248584e9f0953e3a826ed6169140e01813bfaf4a687595c9b4ac0e018ecf9ee316b23c0f4f8f4562345413b04c061440c7e3586808d63b20ba8023d28ac8bc3521c6eb93683802130943f95d0a8ed0dee03c26230122868f76b1d88d059c099cc04822f34cde2e82c06aa0773cef2c25038bcf52c309ad6e1e413991)
(br 174
(k 9 19 0x1cc24cb3580b070bb981e3d1c8823d57a756297e62632426023d378029d230d01ab11ee5a04541fe84e694d149c223028f44b3bbd0c2831d85fccd635b983585f4c3e7420d3a3a0d3085c3c13739143a173bdd20c0bfe3544176389473f7409447d2c27344b64d0ca8c284857944d3961e0a2694d048787fd3d01070ec0a6b2081c02ea06014d6b105b9a0405878ee7403b1e53831f35906f713d8a58f4720196c0f8783e3ff0b071ac49310466b0a82c7c0b765ef65b8e496010cc0bfd3a0e1713068762ae6ce04c1a036b00c574aa4b6e05351e84c0619c961f84c3ad635f385cd40636b9010eab34180edc264b067833ded80dac24229ac3387f6036b79a584a0869db2cabd723d012d66f7b2f00a021ad2ccedd2f0d6dd730905e0522a0ce9da18060d0fc0420dbba8bc0b1d8d20d1b9847e0200ba839e28d97dd8150a4d775b6008416bdb43676d)
(k 9 17 0xe19d799bc364102b7b455b9d803455bb097606c04610d1d81c5607965dacc4a8618acc4a434b02b30f08dc593b0381ee8965992c57e6e104b74e4095fcd232874285e8704d456572128bd0e855ca583a450084c0fb628d80d0b9d4825f45158c3008fa1c03a18a4020f850665b1f8e91564811547a411da1a8ce8aadd2e99a2ea76145f6ed17c128643958311fb10245fb0360286a2960622b347eb11e9c2371c8032c8f8cb1f8517d3832031e89d0a0fe583e73ce024091587f4063e3d58bf807020385eb20b954053b378047d0e75ec0b218ce058aaceb95f0acfee72b81476873a32c2cf23246c768607976749b0d8ba05433910caf7417038f45606db3e11594720fcbee639673943e651f8ce3f51591141e0782fb2881462590d0bb981c0c920040ae6218aa06c340a41437326c36c34f81b0d029050ce43b6eda2981fa79048bf603188ca588344aba258781f650c829b5cc1cc947e6d5904a0d5e17fd623e31392bcb2468c883098f27c124e16f630c3631433dfbb5822f088ca256dd5880726091040e7b25b74ec01035bc46c204f75240c95a14a2b1048430d1fb08c4e468b8404cb154be371da180c1c1d99c16d30385d0d0457a182fed787c3f0047eed3412f6128c40480213678117ec0f00dd8d80f41848c40e8217c2c0e0fe1396b35)))

private theorem closed0_42 : ClosedState 0 238 (0x200000000000000000000000000008404000000004000000000000000001, 0x1155111501055d5048000000000000000000000000000) :=
(br 106
(k 8 16 0x2f4b279ba07a581109c2226844722e6f0f588ef74174e92cea6ace061766dba134d59c9686079bc920083c22452cc692e84a1018560102aa802035d2846fd231cc967b39142dd4d913d1240741f17dc088a17da1f7123d4d01fb811cb2c3f6ab2dccac33b44229a3903855029fc32114d2cc88af94c81c925917fc5924e88b2c50fc8fa19a8b39b3787fe8d186431f0fc82bfd320291430f8e586b2497b6b)
(br 78
(k 9 18 0x1a80c6150884164e36dc878da0d08ae81e3fe82c5d8e00f4d727b0357417c9e40f5ba3dc4862a25a081e3b0d49c3b990b02d1205b69646ab9094165c9a8d8086a0105ae44c5d0e51fcc584c11b906c6a137f0f118278b3d955ca07bf8a8e8385d118884bf126b687339448a72ba072c3bdd4d15f36ec2e854164a414302a234d4eb3684bc0d0a87fe251050dba66d081e410aa2441010042c1d3c4d2c87e03350d60c235cb6866b914cfeb92700f94d66cc8380e8555d4e4a02a9c3e821fd9784a5d88217b74d1ec079a70918ed3ef4008bd72ba4f1029e4b225e69d17411124a131d8a8011689a271c3920a048dd4491a82a23191f8573fc707c1f44bd83d834853a393f0c9440cf12481606b9288ffc7f0c84572510041a1173a10f2f4a62946a0c927b0f853d10a88c66e5194517402052281b17c94c3f0380878f606d5592078f16122c8875b1fca65a1681584110eb285a16a6d48b95e889051481344660706b8a7b68242f4e81c478ff0c864907649bb04972e23fb731c40e094e8710110a46ec27aba182ff04e18e223049c88bd8c2a90becfebd26872db2694bc492268421d0583843714f03ff3c82dc405ec22bda1c260c2704a0c833093416430d18506093f0347e3b150fe45cf03f20c89d36f403fc0236138b11353d)
(br 80
(k 8 14 0x278730987974bc2f008a40d3380d4c1513118b84681b3bc43e0946ca61304c550cec430a80c3d81a980127038b74981a34da5a463f3d07f60fd9446a8d0fe07ea242ff13369de678d390268d7f348345a9a03f3b6c515934a46d44b0c7203f6e267801028f44d34e26a178021fbc1007ecd44dccad0dec0fc87f13390450282d0ce65158898865a0d2b1f6b1ec7172b58099becba3b27a1ae4467a1f49)
(br 82
(k 8 16 0x8f01b545253374933201c0236535b21ee40785d8ea65a5aa6d720185b968a1d2304d1c88878cb6b1415dfc3c479da1c696d8b844a413a4a3b0f0b9380b272d588982527a05624e20d491807030888cbb218c8b5b43f098d00673ef03d2c034791e320d5cb6933160942ff4bc5162012b8790c2a056f0da30d0eda69a8a1348e6db5da0c07e8748afe870d00e9968845cc0fb130d2022d865163c1ff8733906879059e432d6d0322ffb6a4b1409a18274203f2cf436d19e3fdb03f44fd4d356b)
(br 84
(k 9 18 0x136b936ed8536d0ff4ff8a8d26c3e5309286261c9bcf66d4bf1225e2098673c065317a06a13d8a79601c082c1703fd8e2389370909925864266e9b36ae9de4fd924a63bc24a6f11781c6c1c909bc0a0b5e8bc644b89068126f5e8bc4c3c0100c2f1c6287fa2ff158b034013788fd20db8f6434490a066475979d4123201f3b088a804010dcb23077cc0a8402073d8f8444c11885328b0d22c447e3a81c6437a18980fd51c54d10c1a0eb78dc2a218555c6a89cca92b13d8445cd88fc93179952400c888a59344c250384c8a128dd951e22d361568d09edbc640c84d5c12062690c2a0d478e24d130c82fb036d00d727b30934da5e9ecfe225a914127b0d231bc6f4b368276d819d81ac2a67a258240cf883fc368657416b62690c7f1928824f48b3d91219f111432131e20d0ca101f9730fd945343d9c5cc073da6cc8433900e07e7bf803169a7b1edc2398d904bd10d4f6d62563e13f43fb44f69a3e26cc945b44d19e1f013a938194d1dc50fe9b14cbfbc450915c1ceb1e0139e517f03d6a09bd2d4f424a5bd85d2b875fc9225bdc588898b71ba6856573282c5e1d1909b162f1fc731c90d42562f04de857096f4d81d009bb2898ca09533f6b)
(br 158
(k 7 15 0x292988a341c9e83c990c9141e9606c063c33da54c46094bcef7f43825696794c1c6c34118648a22265450cb41e5348afe4c8343ad212f347322ca27a9a2226dab108609910a94689f2225b4d03ff1764b41935cd2287de4ff16d0da4f112da040b08c265ab104cfcac7c0249b1baddda0daa9a2182f131bb995e0bd827ea9d821f66a188742c30a75ae68bede24b6d49)
(br 174
(k 9 22 0xfd761f9fc1e274687cea190de2fb148241f2c09390322beed3a34f45305c7632668249a0e1986e0709078469f7a2686c04150994c82eaa229b6c5ee8c083e451988d192909b107ae24d1999a27a701f1e17f89ce4299f86424157514472198483c237a199d4129e0461fca2c4b9602078b60900a88e83b482f40e4a3f94d87810b842e1e050903c1c6c250b89c0e13029d82e9d12a0a588a5301a41058b95e3d523ad4cc23f09689148b95e3d523e30aa444336582c8f1d84103d319806571b4b042226199070542105c782e4e9e03f23e0345c150282cae1316f08eeecbdec6f1747b0b228140700822036e914246d320b899282ffc4ca6255b8e62f1e81c0236ae27aa9d82792c5e2476550bff5d07ffcc3da2cea0a182d1f844f70609b9224222f017b64f0487bcd278260d0d24110d222062d05c3a034c9b83444cc85de211934961ba2c4a15c46e2fe611b010065d250a8f4463a0e09f63d234087fd1342339218081ff4f7125866f41505865d4010e88c050040a360b0d168051b0588c54bdb43d02c7a8d6d1d49e39a65b5c4124c86446893a84c070881201025d49e9ac51d40e4f07c9a21103c18189adaa226851008f40091a65c535b58209b900d1b8d878111f8d834a67a134b07496071c81f939915723d234a25213621aa3fd3984425726d49a1)
(k 8 16 0x68ba5504ae492420555c028f0ca073d82444de6e9dac40c07509bc35cc01834043fcb794807c8440e22a6dbcae2b09c0e760653a352415c091783fc4b04c790e6bd96e070e915b4645743827014384e8a7608413427b0a39e7f1981806510e9ecda22b98a88839f789dc4eb3fa6ced2e1ca0892b92105514b4732d8ac663680d44821c9046e493d8e914348c712c5823f3dae42a5347206a3060194d53ae48a396d7302544445c845b51a7b491320c289c8a44427289940e76184239af16d04206127584ee401c7aa43988b6b05ec1fe802453b17f22893e4d2223d80602452d0f6021a708dcf6262e4048a9b6d2353))))))))

private theorem closed0_43 : ClosedState 0 238 (0x200000000000000000040000000008404000000040000000000000000001, 0x1155115501055d5048000000004000000000000000000) :=
(br 100
(k 8 14 0x1e5765da0d7259b5274fc11418b42c31ae6d406791fde8c37113ed97260283cae118141eaa1895494430bae82c24c9ca63e63005cc22066d45416e25e09c7c424500f4ff82e0c5c4507f088a762303dbc3454e1f0327418440ff60d4dc42410a1866eb2c88c198f886f4f201854450d31c9925c4129e22d7bd236a2ccc0b108c57652004ddce0d168c40113532ec6203195c8620d6107)
(br 68
(k 8 17 0x221144c0a03ea844640cc45324d168a7340f95ab0879050c8027912859f852bd33a882d0b54d4466113f8ce7916af4fc3203d140f16858ce1d076105a7e2901d843326008742d22858fe195d06455d40c513c8fc660657eef14d0b0cbc1d548846eea0282c3ac916a1866b51f97e5a210bc0a1e6f4f63006a25f01cfe3eb514ac830b38845f028b4c6cfd17fcb286920740c263782fb1f06e667914eab18250685c3c0a108143ade7e0274203cd039fc44334509)
(br 60
(k 8 16 0x7b6c621160822b21d8440e08ac92459008853c11750c4a208ac925745fe306f41e04ee434b921ae84f95d90f2e4c188b514ba4362b383b271f81fd07c9242481038db6296dc8667e01c3c721b2e81584a205fe1fd87ccda20fc86445b4108a8e4160aa88440f610444e7e09a5f96713d820fc846f4028a2281c27308fc2216038a99864d52c88a1310ba82e39008590e3627ec3c1b4083d8422038c94866228cd5445d11e40733510dc37177088d8432ba17e417333b4a41c93a288ad50a83c64240c188e40486490481102cba2e4e3387442c209198221680a28640c0ba18063ab08f8220319d4a840880a2b68a12c9b57c86150b827013709c2e43e17917c4f4db25421d0ba19d8aa078e942c32779d14be212341)
(br 108
(k 9 19 0x13c2a8965c1e4f1b5aa6c1173e58553f8be4821b0342e5d0d904bf861d974364130a78041e8a14d7aae0ba784a361842e065f1c42e2a0b86e18585b0d218cc5e03ba516ef2693fe27e8bc990fc663fb08f9068cc0e99ef27e6e5e280d19e5a243b30805df6520393c2fd338e2c50185fa8a07e8064c5fe2796a01005fc3c0bf3a207089240504491b0228a2a089242a330dab867361283c1a455dcf18c190a8947e631987e63610b032b967278cc028a5985c55018fdd637010a915045b1fba416332482e7f2da286c08b95a808010b9843d2eb53a8bc2c173bcce0730809146c574b9d80580cea8476820942e370680915749b105148ce42eb0c15738e4bc9e24866f4442f97a4cf261339984b5f086be37552ea09524f0b4aabe5d0d052456a570e4ce3317834140881c048a36068cc0a2f0881c55bc2d0c8041906805d401068322d07002be82174b13)
(k 9 17 0x1b3f3194cfe290f0b41b971bec16a6c5c226e3b0b16cfe439fce452ba044c4790a61c7e829b21cc61631aede83ca98cd9e7216c2d0c93e4e45fe3058a7231590047ff0d87f5b298b81e6f0e87c0ff05b083a76379642ff112905b13e4b29fb292ff83866078e95c260da296cba1157cde2fb447e1d17430466f208741ec20d83c5cae30bfa69a25b2981e0baaa2ff73a28be16c2520df22a070b874827f0f38a7276ce188b45307318135e83d364e268ccfc32631705a4e6480864c60f901c32760e82c5529a1866530e82c1d864c2f42702a7298a55461538b95c01319e4274db24c679228b865047f3397a7f014d822b99bb7c3770914b33a2eba07ca47e512d8b2338b4a41c55d420aa83c7f078b8fe790bba844e706904175d9846c1591811121b64b845cba20af816215502cecde04a8a2a5d574302e4fd8efb31ba87f90628aead51f2c9388a0b26c3cfec231984fe22529e1381cfea702a19254ea28c61503865bc0b8942f9dd15d2c0c949c87992793f8375d4e8b9bc990f8b09)))))

private theorem closed0_44 : ClosedState 0 238 (0x200000000000000000000000000008404000000040000000000000000001, 0x1155515501055d5048000000004000000000000000000) :=
(br 88
(k 6 15 0x142234ea1fd926840ed8e0f0bc590c4b26815bcd7159d9a07c823ed34cedacd04a881241034c6035c45e9ff04926ec624219a9259217b)
(br 100
(k 7 14 0x11f61281fa28b4c9660368a66ec843e1087c214ea1a481711a29347e0791e324e884fc7e0c5d854862d10c448462131761e156f0c44a1d3684c8c05078555cbc1d87febd04908c441224637a09434f0249e35024ffa23264468915044c24492d8e412e8b89d892ef08357fda64ec2c9d0580c4c23fe64740f824844b318d07)
(br 60
(k 8 17 0x7f47f03e4255b8c446c23f095440c2fd8351d0593452450a4f3aa06a117c9029d50a085209c3c0a4109d142733168a429110309a670f0c4da6123a1248720f1321f165913442673f309a80806232ec310336a682a23042110336a6ba82926a077486ce0ea332ca68041a4221ced0a783103f42d00b394944610599b04320c84467336d2fc52b228844c306738ce1e591324a158b02c3a6f05e2c64216135073c40da11fd164c879140db600cce0980e0c3fb1f1900c86833f11632075109)
(br 112
(k 7 14 0x156795c1a3e07c429926938fc531903003319192484f25733821271f80d094412a7484e651298140ff86c460d88ca6a30e1984a2a0519338a65f94d3fe0c9e47c927f33c1a28757489dde29005347c1d484ce4e5b1f8150790814640c208b8547620895150c21a2805ee1283c1a151d90883cf9da103d44dc078f8841a084ce110fa11750c0885da21e01fea38e67038b)
(br 188
(k 7 15 0x85344b833689b01670bcce5b8e431891ba6c6124b246c040d808924bc22699c1a396f0f33c629b16a5724b39b57418c045e670f068c46c8c19c8d124a1290c6d3c388ebb4723984cbcce6986c263133839d86f219d4f24f210ea134d72c5e43212dcea0da7a8b88c40be51462ce2a1becaa129d4af929448e45d8ecda9d24b38ba968a1d41)
(k 9 19 0x1dcb1c934160a83401c3e2d362ff0ec0d1321f8b9601c54161b068f90534840583c720fe8998e410d1cc81dd1567046513901e089d54404094541e42510706cc41705a2e110c41c3c76c7dd4d11e8205134613503f28ae906a01229c8b49a2e1e0d8d48230854744d1a8b42c1d9c1b00b1c765a8c5820df481ef2071989a353abcc2d0717de5a79babb03f4dd208820f298b80e314e9d8af922814de230380a9ec2ce520604a2785d8e06ce23cb0274a56c7ef1cb1cb38010f0ae014d80cce1e2a9d88f2c228143f27376e65d80cc702fb7681928078a9755f22f9639810ce1e3b0d827db92b1c363b02aaf923cb1c8674d03a9a29cb1c83a8b681280422391921767038d90e321681cce2626c48781e670686c0f8e06058bca219c5239068645ae6eb1122ee13706c4c3eec00d571c3719c0e1303095b43c0a760b93aaa5d05e25052c4d9bc2621058ba031bc541c213899d3c94171d99c255dbcc760e2f41430aa0d0ba69d25b029d46353ba6f41472d359c0417f99c1087904671b679c842010583a362d8c251e90cc0a68390c75339e40581537a53c30879161f18f99e6962db558a0fcdd8c25307ceb021843c2bbace539a03d8c5a190396e5b839d4e4535a9485e179d48a07250da18d443019d42f01804b2352ff8e24d669247fa0719a064d1f8d43fd210023fd9d1f0266a8f04c66078e9f8531fb6969240293c7623038740c922d61670f24f03b394c03f4e78f2e901f1422296d31838a19b4224d4f0399ef429319d5640bf4dc3ff05a074d03015183))))))

private theorem closed0_45 : ClosedState 0 238 (0x200000000000100040000000000008404000000000000000000000000001, 0x1155111501055d5048000000044000000000000000000) :=
(br 108
(k 8 15 0x1bf44aa6b03cd63d737988f070447a8a01c19110f1be45d390b12d04943b22b84466f150e4821680914dc07298a6ba2a854fe4589709bc1b22a7c2a461a082024533e889e3d03c9e16010a86e150083ab8cb251b93e0092a78562457008348a06b5aee784a454f8454f919c89a5505914f4208953c414f8548e24e7ce19c1a16339441a4519e58790b022462951004f55427858044f9440416059e8687fc33f46b0a9483fd20c2a2329cb6762935cc5fe0183892834f4069a9d1d)
(br 22
(k 9 19 0x318c4b2571646bde4f81f2512900c3516427769a0e0887421098443a36d320c328a122f413ce1508434e29e3182b8244534d4e2492f1249a31b8bbc1a0715d3c5e39845361d1505f366f1fc120d6b1b26d042083506d631854263105f73f36375d0de9b014682aa2211882a77e8842631e7554318c6a088a4124209eea1103826346f35515c8c41d6ed8c22099f051398346c261e079ad753e047e8e82c44d4f52c0a231114d3560a7fc13a740e9f1127c86321235440f95c835110903d11189a80d2c0d4221e08824a246429d0d40309099eddf9863a90446a638b0fc323531b78260b2589f21167044c6088573cb428844cfa23399a2c1e580e63178c60300b89a6570901267004cf6e2118c7a7c9b3799c61318c442023601c2c021d09476010e9bab8789f2b9641e9b649284a0fe15d1741e370041241e704ff37738021a311b230064ffb18d4b201f2c601ac99e7c4ff98b59c8a228acae43fea7422136336d1a3900cb222ce1e4ae010f229d42417d90812674927c9e091a81e152103c9b6320ce81913879ff4924608472130e9295c02119be481fc804ba07aa92807b39288dce8237b301d3f92836d3cb0f03d3c2a23e189)
(br 112
(k 8 17 0xd81c0f9cc2236235c9284a6b118044c6b04ce603011186962491d834251de58a8d62319c220ce8928461105b980195c6c46192506c461a4fb4f8210ee5844545d3982c4c070982ec73c0547d069f2980c1e768e5be199bec0fb0fe46d5c51588642574acf9c0fe8544a1d8cb9c9f6aa03c22afd12a0d66198441b9e1c87fbce9d2345648571f0880c5709202792b83a761e5e9196e2a4fb0645727d81b0f35a5844c6b32903e45088d572721142a461a0be4029f6aa0c92111dcf739b870888029215f45839e1e11494029e0d84c0887e7b9c8c2511a7c23e74189)
(br 191
(k 7 15 0xe417a18da7c1d318211d06cf8d44e458cc6a9a2984dc37a022de6a03073d02a96915361b013d179185b82c1b7a7a9e4d95432b711442361d13cf4462a38454020b8907a4f554fa24892503f94d915e602464b41)
(k 9 16 0x13964529d3a97a114f0b2513fe8041c248921f92e407a228ae51e590d13808410689e7c460c652b99f11baa791e030b2890f1bc4a2a7fd1383c680f3f8998c2a0fc3c847a1088cea1a5e81f96231eb6d72e26a26c7cbc00bc8a4271be4266a00ac80273b916cbf0c806e90105422271a5a2e4261601ae4e601808b76b13d19b00cb2b92185401391ac16150d0940fa6cd40602826e0aa1a02de1bda20f01496704c676f1b9140100c22b2355c9bc0129af4dc1c2f27c01135c8543d360da3c6a6e3a1e90e9b039fc324a2489a32260459cea7fa21cd36ce9f0a802754ea28949f709ba0c1802018269a6717879ac0f8859a6719c22191a898786acd5d1746f3f96628c46a01a6a9acd07179ea580f94181ff39a6b34350d124cc0b4d9341a3c92431350f27d048f4daede90637889065d8c535656227ca24d18c6dc8385a412e80c2d1b894ba02ea11a7c4488d349c4fcca09124c88e346a1a531fd721285406212d37838a61186baa789f58b180163248f80fc84c7cd4bccb589cc1a0044a4636078b4469b410a90610d323903510737a0f5897e1b1ab20768a3ff9bcbd371bc34b1058ac6dc80ebf41ac4312dac40c2b805631b722609c3c2a371361e026f0dfa2260d3524b3825d139b2d3e039246a2f3d05f20704c6eae49018251d37d8d80f94534ea9f1d410df20f1fec0ffa7c2676d304a3a45411fc8bfb92699c13831443e67355d4bcf)))))

private theorem closed0_46 : ClosedState 0 238 (0x200000000000000040000000000008405000000000000000000000000001, 0x1001155111501055d5048000000044000000000000000000) :=
(br 135
(k 6 13 0x330b441f9cb58541fbad76020f148fe1f96d3202410964a1707e067f5c878860301816700452a20d6292d818459c7a0e3600c1c640ff8f40181f6a29d03ff113dcb23)
(k 9 18 0x27c0153e9d67288bedda06068dc1b89432223ff3d0bc321bc0a362f07fd9fdd120286c1b648ec3c0e1986e7c110361b760300402818fc03a2070141ff808693e22ced604406d60de37bb9f0c9e936d31b87801b54d94411229e91992232293e0103818d80f1e80b1b88190d8aa37c8bda73ee21601f99c8b7648df6237301ece071b08c2328809b81c888081cec7a02a233e0bc143713fdd603761bc6c0c6f028c976032989fe27d9d8150040e063613f6363b12dbe4836173982b6e076ce071b5b818fe40780d9cea5a80d36768d8091b89e212d740a67113180c26432226325019720312f088fac5d8ec961e25730021e0d029ec0783406160e0067d74de740ba36053d28936469a639760ae49d8945c80918bffcf2c9f04a379f2882974377580fb4f818d82e8bc967d8e1600a6cae45168e10f1281975cc0a81e15039f13e0aeb1be49f01aa87fc0add8d6e6f303d3a0600e7ce6dc171b8340637020c9453a0a81c9ef2630173e0793c45da39038180d0fe536c90d8793d8e021c92d3e0da78543c8dc361ec70addf0c480442e1e0d9d81b3fb8370c89b289cd9c737101606dc3c00ad287288793c7f29673882e6f008dc17c7bb1b06c4a3701454ec574c97472bb3883dc2170dc9e510fb1cfe5ee8033b359a2cb9f0c816250adb89e1b9eb749f1519c2a008398c5e36ae4f86c2537a280d0d8bc1796432227b07e944140ed62b82c363b0aa780519d36a61912b5a0aa88223c1a7ff0fe53a197992c956612accdc1b3d0a84ecf864949e3d0af080706808a4364529865ad740343fe8b4aa233e4f86674964ab38943))

private theorem closed0_47 : ClosedState 0 238 (0x200000000000000040000000000008404000000000000000000000000001, 0x1001155111501055d5049010000044000000000000000000) :=
(br 196
(br 104
(k 7 13 0x4d9bc7416339c4068c59c6c049e210024a3b35848165d1d904d61a49d2f274047bb62605c546635a0cf8ce024fc5a26074ae5d99098f6dc5fe4f8253b12478050e9f0047a26008f53e6e153193c5fe854bc6c02c5c3a075ad059d6a631983)
(k 9 19 0x27c4ed3278060ff84c4f84c94020e4f179e8223b1f80c27058f40ed61b8b8d80338cfadc4f848bc0e362a1027a056b176d68220c4ff3d1785d3e3f91e64a15008ec823fd876098a53eb9013d09406cb0b27a05208fe43501834ff6d6d20766ab93d6f2dc369f6e804128ec123f90ff812dd1882e4f9bedbb077e6e3a04cae1d6e8cd7a7a1717627f885e66fb1ea08823d0b854208847a3337d8760cbc0b2295dba1b0a8047b3e04b6e171d82e671b388c73e6fb4f9b3841dd301bac9e27cd61326c1a5e4a1cf08dc05398dc064f3b039e84a171da7c2f21c4b1fec6e6a036b048ea08b60d658453b4d8747a41130c8aa3f4251be4de010060ff84cec2e7385c7236ae048547400d9c6a07178d93fd60e98d3e82319e80a12d60d87ff0abb4599ccf47215e15707adeb370904761dcd8dc17cb84821ff1dbb13c0209128c7cc350285caf3a0fb00c1c8740c22928d94c3213c3a07033101c0387406e23139929b8371ccfa74e6310c49c3a0a279bc25070d6b1ce7ff9c4941b0ffe4e073b1505a0293e8a69031aa6c01cf894dc012ffeddad0554710684c5e3585c620500cd8570b92c9576151e9b84a714f1664a123f91412630a8d6179b26c0409482122e01094020e131e9bc1ae82ae116ee71a93c5d04110d5cc122a8168bb84dc7fb839fdd0ba2e1ffc009b93d74aa4a0184a6e3fd8024f2aa293e559b419d89))
(br 116
(br 192
(k 8 17 0xfe070093a0e9e407138b494dece0249ec43c4c679ac2e0983a6c3c6464a746ec081a270894837d84c748a72ce1e0091fee164838f70084d3acb1c8149554c42899c62134c43e51115d87c481c91e8b008e9cd921e05133b02c35b8b74089284822020eb4f25c2154424a6480b849c6f12984d6c90d0f0d6b11d04c4212011702cab8e6eb85926b0740b0ed38bb1c1c0e6c44209155cc3d8e128b83a0e7636359c26beb6e825270c85fb1c82512128644f4409b11b878d10f1a613d107ff2425890d0444e92b381c12ab3e00a794f84d9c123b0f2ccc79d550b8452ab38066c058941)
(br 64
(k 9 17 0x1edd5d8c45e845a41e0995e2c4211b2dba75398cb0f20ce80a4519035a47c333a992831919e152735475a42993b54821d199b8a61f6247934423509c7a114388514dd3a83fb350221f3a3e0fd0916c9a1a4f5620fa983baa21091a4b134848d29ed5bd205d7340103c1715890d8f459aab44573d1107d64cd3a825a4010bec7b6221cc627d9e9043d19849d4208082e6b0937eb4ce721399f0744223f4ffa0137b1c3d4480fd33fc3e72b202c7a021d19e47f87cab3e4d270cb48421f03f4d41c169859e1e3498504408a8827207ff3c9c15a90af9a9138942c6b051020c50211251d88207189cf3b2cd1cf270741e0583c824e0282c3b52c2188a93a98eeb6ec454af41f2112cb481e390f8c2d11b2ed3a271f1a06d3605fe990bf43f2c2a2b85cc20de38544bba398e40ad6d2139842e06804260bbb31472d65b1f21cc2de9d3567)
(br 154
(k 6 8 0x1989d5c110689c8c331d87e7f1888de84feeb54b29a9e184d50641888484e288b255111ff462020b07)
(br 190
(k 7 19 0x4f8836728817c94da6e1091f4086e37e0c2e1918832311125648df5b9ccaa17251bd983fd9e43a1617fe730f8d422ce63c24c94c4d310973c1f7402c041a0df6e637530ca7f843f964a6c374fd9dd878990487955969e1c392173242ece2df26043ce79f06fbe1098dd3f763607c47f97fe9f01eceaa9bba2a07a08821fc9c236002e13feb24421e408843f91bcb23)
(k 9 22 0x393d456a670ea83670b91fa219f02a8fd1081cdc25094e98e09bb0d8ea4f00f0abc81ecfe96731192e10b98a044207dd93ec2506cc9e10324a6f9098798e6e13ee1ac3a1fc85c02025ac4c3c0b4fece090f2501ec70b848c84db2468ac475ac8ace1e6209426090f3883fe760024a3fd83faeb049625722936020947e885a6370f9f0043fdb044c4a67b988acfb12319c12075a6ce6b04abe43b098624a35f3858d60aaa09fe375890edf08828aa8a3f898780f6b79b1c078ef75926b11f089fe11a7c84246318b844a023612b1c108045e9a44de6191b8e88d5f20d64e510c833a23a7310e78780b250b9bdc2c91183402360e03824460508a461b19e6c0b760d917cc2335a7c76251d413901e320b005838e8145a090f6385a7f3c8161207252b9bc2e67a6c044c0f216c94d8986fb0e91fac9e10fb704e1712a781cc4130685c0c8780ad61209a6c2e02189ac2f8e15426160e6e1933a07d8e4e61e0043d54c70ff81d1385c32070fb7189d8320344b9e3f909e6c8c170d1348e82d63de4a0e8684a570288cdc871194c4ea2689bc4c55450c24a5899dad8e09474262e230944642120447ec94d85c17649387894040f048670487928cee61284c5cec0d0b80d23094f0c406a690f8167458c474138451e510f188464a020e36419e48ab116211338f934b1f30bfc5779a04c911b842e364fb09076621b4f07fd251d82cce1303cb6371d0715cb)))))
(k 8 18 0xf28ac41f6889c12736703e3a57076b0f2c90f63836ae7628ac4cede318725899f2c6c7fcf4d8085cc96f974aa4619d2c2eb14103a788246c166f116086f1151589e8ae230b9cc2115d66130f05f1c82119e805570599dac24b50f9ad623f09904040109ba80991878f4ec170091f720b073706c3e1304236de170ed011b2e918469d41638026f1bfc71048fec4207404465361249e8687a890ba040846c2ee10f45801c3c8c84ec21028766c076f588de9b3dcb15)))

private theorem closed0_48 : ClosedState 0 238 (0x200000000000000000000000000008404000000100000000000000000001, 0x1555111501055d5048000010044000000000000000000) :=
(br 154
(k 9 19 0x1a9a44d9a9b54c2d8b0623b3914c7836509b4f69f5527c74fc3f06c26b627cfc741f8dc7a1c47522d86a7b493308ce2131443a2188924215d9f0065f331892554089edd61d9f2a48c111a8a5ca18bda99d93e4faa85a7f234121d3e132a8c784011b8c6b1149d8e1013c95d3e266f81d1f82d6342033d9d8b46be1311154e35189cab1398c64231cf9c8a4f6a618cfe2d5a818c42d16dfd63427b232b076314d21a742b0550f3e3129035c42b9750c52a69f7a0af94c326c2bef18a186a524f9cc0160a0c4f86f627ce68696148744615abed07427620d1a4f43499303f0106b9b04564d0f786a1210ddbaa10f1cc737126a4c2e8ddcca24118d345d08bd9ba72561cc04de1292ce61ba1018789861bdb98e651f1022a173289589326621683b77b9bd9ac269d2d46631a10ec4201037137f588da5a6318959c97c8c2ef95cc388adca457360b5856032f9e4ae3ca3cae8a2b914be0a763d90a9b289f07f08266e1fc4d2e0b0a8d8062b82c9ed6058e112b9a7c052e22275d0958a0327c4a225f1acc5542dc26316b1ec6a220246349edca5100ca22904e466a22421c435a11136871509746c4c2a5f13e27130a97c623937182d6833dc78e81b42d5e7d6e1b1888f189297c741b233b07)
(br 158
(br 100
(k 7 13 0x3bc2b80482e66a0b1c41332a25cd4c052266a71730da582d29979b47e538880cbd5487e292f2781c0663052e927de8160e4b2b1f9f0040e69248b63f028e58d821fe527c3e0aa5302b98e50cd4115a93411449a89e0b4f8f8a673d20e639073529319888118cf9c43e2bb1)
(br 64
(k 7 14 0xce0fd93456c1458ce27b104e879f158880fd0fa3c8721c552282c223ece6087c56ea4e310341807138e6c4b64d0bfcd42b0ac1c2b588c5824d57d93fa3f8885e87ed8a622d9a41b84e84e6bb074d3541a88b51f4781fe5f05a03450ac7c1fb2fad8d42b0399cc573516d)
(br 52
(k 7 12 0x3656a8464e29c9d6a310c416bdc5fa068351e91453e672fa86fc074f8ad6c4cb194411a898c2207e97c0da42b1440fd328ac0c238318f9704158fcfe009fc0ea2625f02b515a9897e244fd3886313f5cc0fb608751d41cc544329889cc65f0fa12248ffbb35)
(k 9 17 0x167112c3f6690bfc0887c822889c3d9c673881a2d0889c7e1eca138ca1be92d91a8718b3958135d2a8261e3107ca2311a93e2d2b0d43c2c1c0c0d9d456a2530aa5a0194dffa4751f91fe0f83f6c5ef118168f80d9d4d6c710185fe6ada04c6c550e82d0432938345fef4b051422ae82d6c28b3ad42ff07ed837e3516a2f37e8773a0d58a041b1d9453e1ddf914c4ae843947fc42ff2fccae911492e91f6da359c788f8cadb6700e679f0b130aa1d05b3af9d2631fc7e00b19a44c22a226c8aba41105c2054f1049e65029d8251b94462160e063385138aa86c45074bfe6e16128263124a0c0607228dae83637248fd06030fe3e01627d31a4901b3a0d08e9012281c514f82851328447e49010e80a22a984e7d045104e7d75b473289a82f5bb38e600d9eedca264d95c6a0081dcb12715306be2620185b06272888a0b188885e23f5c28205bb9f0040e0980785662f5d19467ef0983462030168336cf9441a3139838065f758453493ed3e82733b0e6312f1041cce71b301899c7c4d6e0690724ba4fb39f09ca58268d1f8734f93eb57f0e66a5b2ff8e7841d3f83a7f7503994354f96cbfe6e648e60a353f9d8fe3f83837019aa0d94550683f235019ca993e5504d1a03228b46a072fff78f85a390883a035ab156c329fd5fa8a17dfb388a67e506eeb70de8fc8b67039943f16e7f890e9b86a82398dced3eafd512dc062d174aa371959e5ff0053672329443bc21fc050e766a1fcd42e2d4503a7617bf312b43))))
(br 100
(k 7 14 0xb7458c69916aa562e26d0b6f207975c410c2e3e6310ceac4aef41188554053b0aeabde11894437aeb08cae25e104a155b10ac44e9929b8934bc14dc6f53c31a19c496199de7e17a98f8c663262e85e16b118aa43a368742aa9710c40c152107)
(k 9 22 0x33afc1fb0f15ced927507f6113f86c761341094ea011bae81b22884008d9144c3c3b11a084abb060d81c12939442e573488c695eb1ae80e2d0442e4e87318780e0081f14316987416f24ea2816d282063f8b50e1da0d3c5153b385f138440d060500475d40fc19790603094be020a97c74760e2a9a50601a0d743387c5a408748a2a5d8d5382701632ff817bc0f82a5f0b9049da2064907e506419787e270b808823c82c541c4c2f27ba50e53904ba0fa4d8d0e06a67386cba7f1e45a3f0cd04555d0331430059208c4a04010746618f793cbb2885fa0f4097d9c5c637799c44338887431413b0304d326777c18c6691686303418980663260260fd2a8181502832894ece1a49cce110288d3c11046342fd3198ba874c6d097a68a103598c453e48786e0fd0e27337484cb6062e0c685ba570b96c260b93cae87c20095cfe131de531f33a860c2bf49a8b33ad819d827b704c3737d8bc131884536848cac3a81c169bd8cbfe11338f93403cc85c22a2bfb0be15b3ce41f0d804bafe27ec3c9c7513d884d83c5c1593face7605a9bc13387dfdd468885fc45261d41fa118b2702c422b7783f8bf2ce2b271f5b299a40d06098c49f904411070093ef4ce8351290227f907ed1ad1318f23c8cc6e16050b515d2a60942fa22b038989263044b6d4d10398e4c490ac2e7e0bb189332131fd145b198825d03fc5c0ea605814760a8985d44bfe2dc8a5706ea616711707c5e077498e5c3c8ce24de3b64cc8671585d44a63f318785633233907c0ff67ad5a22b80efea943ad84e8b968fe268351296d))))

private theorem closed0_49 : ClosedState 0 238 (0x200000000000000000000000000008404000000400000000000000000001, 0x1555111501055d5048000010144000000000000000000) :=
(br 162
(br 104
(k 6 8 0xdf70801c31b05e042d51454ba410343fcb3f43fb504e4c3f2861b45a874309e056d3f308661d1983)
(br 90
(k 7 14 0x308afb16b3c4c89834131285532d2009d4167e78a642fb2d03f215291f6d0cf17d87e07faa6241f20fc9d061f4c86e6787904368a72430bf243a0ce54c67b4a64250596aa44c3a898613483e4279e3f090301f201f24edf43836415983d14e41d1bfc8a860790c16a603eb3079c90da4392d5489e281e17e83f2996890e4d0ea2c1cc693745e44d21f4839c53331)
(k 9 20 0xa6310e8360f0add4533fbc9c8eadb0b754811847fbde3ca848c629a229043a629846c5509826171d95cbe1634914220279c3290c41597e4f20bf40fd3c83ec5ff29cf06662949389f2690880b4561a9419aa4588a5f9790793ac0ac4568b1d0b4048a0be918a67bc9c87e4552086cf2b103fd158583fb268ad3cf2b1c3678ead117f949aa933082c566602687262aea8445203e45362d23bec1b16ac4ef0440f2e9ce1fd61678b5628a2b4b009c93c61679bcfe0f459d25a9a2c5aa1130a2514de05984b4a61c58a28aa9b1690c521605914de362b0c416b115f48662b218164f5889f2d217faf58b260efb692285ac4569b0a45756a6345387557e8147d0eef2910d9e2b110362b4d808568a2e854562294a9c1fee909414111484a0885c562a8b0e055a72b858ac7dd25ab6159bcbe01058534cd3ba4017f43ad8a9010bbc8ccfc0ac7cae0507f2252b81445322603c442e99028a8fc051590c2a412d10c5a3f0982e2a1605c2c0b0545d1417b7028554314999057c643faf5166785c34548f90949e1e0a88d746b4124cbe6601a7e07f93c6cbe5b93d0c01ff1255431ca0a6c041d4025f452baa8947e2610de2223b0b8aff03fe9c1701f2231a05f6862f87c069a0185dc60c550685c3e5217c4a1783cb0b06e1512ee8be71cb1966f11129ac3482269982b4b684527348be058c9840706219a58612c613ab45e2451f1a43e61cf270161deb73856a40c01752c206a11a43e75270d01ceab134898349bc0fef031d3f8d07e5f193795c8b4e0509)))
(br 104
(k 6 11 0x3f1bfcca19348740d179fc9e691541a17e8dfe17da259fa3e86225025f1d9070c0bcb6990d1d8d82f13410ca1b680b3982e1d414335)
(br 84
(k 9 18 0xa7132b6192654ec2e60e83ec056c27f03098c432e78a0368a015b97d840719056a737a6ca45fb1e0e542010ff71512095120c5103b985fa0b85fa288c4acc50a53f28d00a17e9440c27761f3609815bc2b5381d94329843c8609138be13170c4ad14430ac0e71448183ec2289c3c1b5d02504019495d0a59364506e2fb18b14eb3f954ecac6533cca8a0bec7504c567861039fe536c55317e42c0300e610be4943c0f178035ef8e7a097c561f89c3127d96cc25f0119fa25d1584e821745114762b053919417c8e8e46218a280fec2f9031d2287853071d9153604d4f3c2c5b308c4a20b960afbc5018e806312b02c024fc8bf20e449059e0527291f0648610cddd5a2170eac54350a64622bfc3c73051308d32315f1840a43cf062270107ca23a0b029f8560f02b8a68a27500fb418f9455f64780d624e02c3a0644944327e131720c5e17d9a672be0593c862f7307c86031124be7538583b4856513280ed202eb6293a8fa64054ca0c64750b81f830183b486d958ce7899a20095c784d2b0741d00a9ce60d32d13f143a6435f6d)
(k 9 17 0x3a2d3f83c9e2d838c44f690b42d452b9123a13da45a0fc9e60d944d329a42215e2d489a136281e149841c2cb702ca60e7f79314625722ba93c9c038445613ece49e62710c41f93a4f2ca1885f2812048675628ace49a2927088f80e2d01e3ba14486e0e36175128a460fb3340f9218a411278fb4c6869188b42c0b3c8c42984f442e8a0e84cd36e3c88ca631679a48a4e1e0383c862296e74e6763c84a3f691a49f141388d428a054f510c2b1348a24e070a63c7edb2fc68191fad5ccbf4e23d84ca3f110923c06029f99405438fc134c90cb7a41b87d6e569b3790e438883414ae5d5b09404ce4448225052f8c826a183cba9b17552b71b0100dba0d2082b48be1705d3a8c898b47f068b56cac7f02273194d826fe721e1d88c9a9e8a02856cf2f9684a2d0195c2d050697d6c168284c17038cea80083c061a07731d4063ed205a07e5529fd731fd81f28351290b6650d28807219283efe79131188143191a4b6d132866640ca180db64080ce4fc190bf4036190c3234865c41f6225f1d6d))))

private theorem closed0_50 : ClosedState 0 238 (0x200000000000000000000000000008404000040000000000000000000001, 0x1555111501055d5048000010544000000000000000000) :=
(br 162
(k 8 16 0xbd1b846990d1f8545f95c16c62fd90ccc24021750ce90e4cd520e508c622a187e42fd1c848358ecd332210900b0cb088c6199096a8de0107338d0240e1c936347a2221c6103f31a43088481ccc6318ea81243189a423529e0622b3cd2018353c560c802250eb483c18cf99548ae11198669908f4aa42c536a898290768845aa3154fa49b1e5923b2b8b0accc2a8bfe5314b44040d0395856a44ca08ac1a9f7ada2786e4c868ac7e0f98c4c451509012d6010d6258b0f9a42234838ae02ba0480e6b318b8750418a69a53c1d9285c540c1916a65421a43245412e8546909865341d29884e5160706458d22d318f8446334834227e26cae2e5d27a988c8b8d13cefb990045645136d75)
(k 9 21 0x329a0089475a68ca65d404c3204c324ee26a9a4161bfe66240f98d0908c629e279c43a7623c3c22830137a83298583818a601a232e90514df1a1211f1a12830f2784d1491f1a0fcb1808ae84011d40227a18e5c40f25c48e637f89937f8d103cce08038988c331a0527d94c0c03b980d6e5317ad20fd8a4e6271e0ba896093819cf3c7e6e888481f81fa86734096273291325824ac01142c557c83f256623a81cd2090940e621111622204577a7f0237a1e6218a0626841f0828712a1148320c9fcdcde2bf4321e23760966f310cde9fa69a86a11299a4530d0186e411591e0e0280fdad81cac3b37e78b607294da980e1300a6e649b23bd1a4ba07004aea6234cbab680da6c628ac6078360911026df068793f440e1d93c120482a0818a18d08abf412b84cec4518a781cbf29824ad0c03548a107d82752a73b038ac742ba9a64bb2983684622b0101f9a75493c2bfd4f32138d6d651c422884242509b893c9a17ec721d088110edf864198b03605960d8c0e06804764f02c420e6a8131e1199c687117f81f2091118818a6411d8a4624f159061326c0c622b6503a188ad503811e5628f27209839062d655329c1d95a986e1b098394802008e6a49e45236d05fe358048623114644d1483229a11336888074dc501c61088494d02061bc860e0331353d))

private theorem closed0_51 : ClosedState 0 238 (0x200000000000000000040000000008404000000000000000000000000001, 0x1555111501055d5048000050544000000000000000000) :=
(br 98
(k 8 14 0x5e83c7c0f16c18331f2280ae5f0bd5098fcdc7c8b1a122b0afb2bf4c252049f97a090ada3062f48f9a9778afd30f4948d27aa607d747a4198cde05876047a121047a1e948083e830bbd002239b2b33045199c8aca47a048c68729bd60ea89b013492c2a0902c1d413180b172f809c86b0e8f853008f8b5d252092b7502b635360b546726060b60d6a1f01f9731300c12b6150a70105818cf05ce8144c0acc2ef5e8f81938bd4c018f8931f15d4854cc0939ea9526b317b)
(br 94
(k 9 20 0x8a7a230b826aaa6444eac93785c461a4484c7a4a2193d120f1509a3e9307f146495c1f70601d56041e1924100e0d0141aaa18fb98416fa681c26846ecdb83438901f289293ac8373815540ec2c0a3ee6078160f551bc4e5af819fe3f060684e070c279d47c41c53c41fb3ff6e0d0c33c04344a72d61744a15071f8534cdbb555240a5914346604cae5f0f0a8365f6b17c2a3ff01ad65fc30ea3f12856dc0fb22a188ee85b1f8889c088fc9ef5260e84411ef02c823d93a91042e1364c221fa93305b29c5a64c3330b1e8292a858aa151da9004292eb59aa01251e938386438aa9745502a4f8a831d0161a2e8beaa4e20d480ba8450589307d94c48f4c5399121129434f0306fa72261c32be2fcc275a90385c1d1985fa32571f358ea53088990abaa2c66d51f01f7519a649c2719a28c9163f03834162bdb9841b0a8ed4818482680dd9ac121d41ff172f8541fba156ecbe19ee8bf96da0086c3a0460c06d67880c13ba35e681fa214301fdd05c056b43b71d42db34342202090300333b7278460dcc73812431ddd03c09033590c7386cd6062f1db72f41275a90a4220f848221f752703c3a7520af884e439d557e724d04b2c01078ea0907dd489a091e8735f8d9b61d551ea19761dcbb70165d174042a0f1f1e9381a0301a030b2e8f566029ee2c608b0c8ff3bd2600844bc8a4f077ed8491f6930269c7e0d0d244c98c3273225323947d8f877263d0164f1f6b05e07932680108d493c320627a4c662a8070b27b5b051f63f1fbb0123e0b8050c7a1dfe3ed6920642f53198581fe0881aa69e29914247f06217b)
(br 100
(k 9 20 0xe60705f629a90174341a4c7c07c050dcc3c8f9cb18630581fe4f1f110a4421f0880e211913a584f9114664b106c60fcda85fa9ff14b046f10c0380c5a560ba9185de0700fa4645ea60640d262f331043a0502e5e2b47c80a0f576319e3367f85606379d72f7613f424cf46b6c2fd14a1888b63308af43347dda8f8198fb5409116307e8c674530b984b60b4b6791114c25068fc18088a1514c456a321841a0704f781a2d03cc80e7f16a9856a44e14c5b060354c0661a913a783e3316cdee111854668d0c8b4444c834446f5316c19784e5b2f4bd3cdaa35268320ccc049e07d6d06532f0bc658dc4a901856cf1845a5b0c80c2c05a0cbca92b07f93c2d1baf6d444098885e790cc19f81601c5e0be95498c33060305a0e2fd98c06bd20c7e6301af50c5e56a6316a81fad616cbdaa0907cb6d619b882587d541f168c746a432228349)
(br 96
(k 9 18 0x4892368bc124f29bd1883e0f5bd36c2490c2de3798447c9b8f818aeda663081f19ad5b44e5e0303e272b688bc2fd5bd0ccc11987c0d6a1316125a20163eb63f5a9593ef4b503d7e3e378184d49162f198ac0b034563b050fc46b307904be171983ec7c03f40f95ade97ea415af55252794f13f65e83e4048b88cd65f02ecc1e3e06a60843ade2f5e81a0f0285c7f92b8debd368bc6f36af99a654c0b0695d0e0fedc165e0682c2e9e169b4af541f60924295305c6f2f0099c597a6d0b5169fb24b543f53060b83a1fcae82e2a1847e790c8ae4f3ff858b657136d03202afe4052b82edc3f50908e61c8580a812b8493ec7c0907c0bc48e47e56066d1fc8a10b36816ccdc53469b426d1008524e052d752d4015f8ac150adb42b3701ba9f82f0ac662cf2311fea88b3f16b6d42005427783f40f9290f81a982b0b8347d6e4c0282db5061d0b6794cb680c04448bed9a0ea1b0c06124682c4907c496d430180806ef378486b2ff79e40137a182416dc4919af4b620dbc1e135208b1b9484818b49c8b19af56a42125b47a01168292d07de824de03e43e429e2b80a016d1922d8959c583a125983e0123f12068602db77ada6e30b54da1e560c89d4216d4c321793ccdb4895984e6e6d8b5497e292d7511)
(k 8 18 0x61438c2bd3a81c058ff41e052297c565eb3c1fc90c07378b2d3bd7a2b02adcea0b3fe902c1e0997d2e0e05191846107331d475268cc2b4507f87fa1922c0bd4c6c0d459d41f273d20682c9a5f13f6a4ef458fcb31862f154e1780f97795856ea194d1f5b6d148667914914570094e160a5d4128a0380e0f9188f45615c026e451f8b3a54e8d0098ba75ea355413d10f27264667541824fc3d228020b1169a5730b6915523e875b1b41e07190301e1f2909d847e5b01cea32420bc7a33516cf014c93c3286da0949)))))

private theorem closed0_52 : ClosedState 0 238 (0x200000000000000000000000000008404000000000000000000000000001, 0x1555511501055d5048000050544000000000000000000) :=
(br 158
(br 188
(k 8 18 0x943c9c3a0085e3a0493a08551946c5541cd0024ffb060d1a127a9d1949ee203c76bd3f9044c7e00d06ea3f17af73cca13704c6b513f4f40ddd60bc740e82262091955357cd41bb2d76554d12cd12a8556d31e683ecf40a43ff1c9044c0b074166e066d1d4ca8d41a28fce80e87a693c0ee20588a7a9d091103fd62934750181c0252561fd85fe27e87a1f0aa3d22c090c3e8205fb06b50581b4d1f0d6301e2b191186c120d4642f1b04858fe092b82c4c45cc090fa481f658f4070bf43f0207e51ac501c3a036883acf2707e58a3f329fc7cc5112b352a4688f85f79a0f9ab1924c4148751a0fce69aa8f2782b395ab2809904ba3e564f750303f60303fd31099fdd506bd14cfebd1cc79a81d03e62032b3566807fadb629a8f9594a591a4b09b1)
(br 84
(k 9 19 0xdcca51ab56098207dad4220fd13f46795c02b5058162907e849b49a377056a2a8159237014221e126d2d4092683ed2c9fabe0180627d89b45392b93c5e01369cc3c0a10d36730280e16059cc73051917d4c43018d9c8724302e5807410d90e0405016721feafc48d2c5db4b0414b6e8988d0204c1712c50ba2663cb04c370897c968162a082c0a44bda1b9a6819130c91fe9d617c90c077683cb016a7c23906fce3f3dcb8263722a0c488fb0396c4e0644e610881c0ce4f6520866e0f01859940310c657e7b053681fe89bf8c68a0c99407b665816066d03806267b292ccb600b54b6bb62899fb9958f826f120c034b609ec5fe0794d896211148dfe158074d1480cd11581c52035a9ec92394b15f2c524a656a0303c0a1b982fd319ec277ba041958e5806070ff45aa3ab1a19ecac26b9b1472291b81d273fac42fd3bc52c5589581b74927b4b1f31)
(br 98
(k 6 13 0xd1378144e2b5a9c9cc074e47c9e73049a6f4618f8242b0e89ce4e6ca1c44e2b34a342472418f8e652963444e1275b84e2564f750294b1c84f9c161b98c4031f7b)
(br 100
(k 8 18 0xf40d898aa7172a6cf4230184c160182c263d4101606ab02e60bc7fd3c92e1b0381b85cdca0d38c48371f13c4a1ba041f4c847946c076071b4de51de031b1f71158560b178c85b1f106790585f6291f2b13731c255b70be431a9864dc3fe83fe4f0b42613fc64028641f66e56e71211f6bb24a9da4250c371e856e520c572e9edd82229349365705f62b831f137ca6d3d4330d241e44a0aca0b0381b98348083c445220c52225b0188fb014024aca0b6f3c21b00c0a22c87062901dda04b66e56491f894b064460be4c7376f89e2416cae369b319126f762a414ba4f25a18110b3283f92d84414996d8a447520286c7583c4c1676028fd760b372b1f73cb06960dd84894c60eda6127a07e9c43e7200e96291587cc6e63931)
(k 9 18 0x4a08052289d949e1e2a9741c8241aca4f13a2826167a548345605f2e71615a98650ea2c6e4485f20b732b2f93dd40503ab616ea816e6561b8b5d49f7a3e03e4cd398560604c46028a725f6e84cad9784f5a8fcac07fc0656e65fbd0fc8222b997dd47db4175cce21dcd07534370bfe190332e415987e6eda830ed2e377102ce4ac00e5c9e197fc8ec7e388e5862e00d0656129f83299654116b123f0d86b98f8892b1c82e5f8a43456159048f9048ecddcc133de5431162fcf20973e51e8a58c31898c732159189a5f0fc8653d0397c64068dc86567305a191f87219c546ad734f4bfd2158fc365487eea9a5f1353a11e8b179c93734f4bf8ab6da1d93c960c63fd1303f43209cdc1e39292b1043f95cf20a0b2b09a3202bf9d93cc207730ac760704b2c1fdb981f67a062206444a61fb293d521323f6531848f70406a68f807c81a273d2941807f92c7e091113b287420c257ce2ea0e838460b4f0317c0957e24e23d0be3e3988e180e8fc4bdce3ba9a3980d01d05cc7c4d834301e5d0fe69c80d03b9934a5b5a41a47117d8fad40fd1ad3ca4b0fc1a1b0d248d31)))))
(br 94
(k 8 19 0x9311d3b050776608f6009184c039da0d1f4f26cd08818c303431ed24418440c86c6396ec860341b6906c5499840364ded8a838b00ca61cdec8c27523d85fb1e4910c9a2f5e86fb2592412b2fbd6ea925b0dcf940607c9b607cc1b685309808864a0ffc72b9e191b18ef25bd8927b04c044635c415c0c42127136812030ab8a7b01b888444e4031d80601e98842483318946123e4c04b0e6ac40c8601935b5cca4038fec0fec44f6761df326091094c325f00c8d840884b14e41d9ee4dc506304c2067bb135)
(k 9 21 0xbf4264a4b895bfc237084ba1d1b28406cb238316e97551b86d5301b082ef9c1848130c8bc1306e24b95829788ad876a091079c8ce445198bc5623087ca5f04ce856618022b108d836d080dbaa974a1004cc8d85cc2b234da0315aa8741e54cb752d5233b0724b38da87208ce47e935ae68e5232183253618cdc46f4e84a5371119cb185f7060e4d547e90464032ba9806196a5aae639233b7b1949e0fe4a6862b914bb158363b01cb0554de5c301cba2b437308d3aa118e4a3b4bb89c88a1d2d5061e4336811a9ad5b4046d32a78165e10c04ad8c1b0984e461d84246630fc4e024fbd032e6210428d192d8fc4eae3a6d46646ca06734520e060ac9a5b0d80802133340fb1b570724aba0986d2e3a961746d2e1d1bec530ca588c4bb0c96322a8ad4c2d2321052335a80894005c53a862b5d06496011285e011b30c4d5c632373094769d0041e0c8cc85c4e5ec03f22911f2b3507760300c57f83f233269ee0ce2e56309111ed421498ce4966215dcc5f53384aadd0aa06630eb88d86e5f01db803a90397c8c620c4f6de5f0c806310e91ea8625f0de010190c5ea687fa393d80c8c1bc56ecf603194ff8a4624211942967b07d9e61207e889e60845fee6b500c1252038241d6f0143abe322d554baa6159cc29b5748450d0880c435246c2046060d1f9c9c4118190c17f8bd6a2b7104a4c660cd4631a844ae2b8bc1232218244c462f837da1a876c622373491821d49b18e2935a904148e4c2b5c133138ac0d1a47b042e89f2e6398346bd8149940f26478c52cf6e61481cf7822b35b1)))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000008404000000000000000000000000001, 0x154110000055d5048000000000000000000000000000) :=
(br 152
(br 164
closed0_0
(br 150
closed0_1
(br 98
(k 9 21 0x4f93e265f17d04328485f0117c2c3c3fd2717c1fd074707cac1bbb4010a4768d13ba99d7c22a08dfa058c40a4a676b1e86119b14d60d7ce331b70e189f63eaf338332575710cc35bb5d4a4cefa8e032ea3b8902c8a720241704e528d75048f99ce4013d479f314139cc6a881820853eb873f4a0a53e0120b6103168542e0c5522f390bc26054b9f00dac2d11854bfb2b1f0a99f359940c1f1e98e0807590bc1e032e8d62b018a53e0a32a28fbea3bd807d4d1a51678fc9c45330b8480a059385c05854159f29337506d3e1719e52058144d3e9623670c2051f8f8261507f4627d5d8621338855760a5e077b0d5478fc247c1d47cb24e3d63a19100501ca84ae4dea50ca6700bb46e060159d82a73d824a26f1bc29468dc125d391f915081f3396995f5728ef5d9)
(br 88
closed0_2
(br 82
closed0_3
(br 80
closed0_4
(br 90
closed0_5
(br 92
(k 9 20 0x3946d66554499245970362a13230bf84111581aca82117cc6618dea23160c4f57b254b02a05330b6791502c59428a20a59b9c61e9208bbf42850442a86c5f23703c7f219a1044599286c89452f9bd0cbfa522250cdf22d09421e089f8666f2290a313d8462c542a8df686235083c126e379150abe920de5222c5d922c8f22c66c64a20ba954de04f448ff2a8ab2fee072a22566d3252ab6436c34b80b6ca2496546e0f59576b0c9686e33193f50a921fb650a24cbe9531b047282857d49fa92ca0c9246f825860a0b15904464ff28c890525d0457665f457d21255b4d625566892d4a6509f51253864922495228640c09d9f1a3489057270c1559b8d1293160386566de3f2cc7e6e426d0da0a1b506cdbe43259f4b5429b5241924896de31290548413f624e164a8cfa231b82d74a13e8dc55157c5b0c8fd6606b0c0d814a49312b3058247f160166c4ff9ad128b4938f19b400abf08c4a68270c927d5f639f18c2ebb5121fd25829926f06d2c1aa10fcc61fca6c4c0fc6e14c6b337011882a85f3420309c0ff1fc913522a128321ff05096ccd34b826e10942f9448246c14273f9f43211150541aa1bf450bf554b93c3427d85bb5198f3cbb63cd48fc55bc6f2a8e264a8c3206a12a9db7e2a088c48b1da5c0c14dc2537954125562c8a2a91f647eb75122a91826fc540692a5c1654284ffd133b38a5cfa150d81ffa327c1ff05c9c6271750ec4ff13ec7eb337e3025613fa2807034cb54c611192483223fc1a4a4904b8c2f7e6f924f6e30486406aa2481432033f0f2112c06a5a9c0d6ec280a837dd54dc0d95468220d6f21d991)
(br 162
closed0_6
(br 174
closed0_7
(br 108
(k 8 18 0x4d0c87cfe26be816c279bd8fad6491da054b889ec0c94c7c26156bd9124128093c25539c6dc8b9a0041f67117e8f53d4441f67157e1806c05ebdea922bcebd1a17ead41915d95ea1efa5ea0ffeab6458b133a416450d198bb130164150b65ea9afa6b06466d97a8bf41f622494b0041ff98acbf33ea05436e1f52e7f11869422b524f228360f0fabfd3f8fa361edf4ed1c2bbe8e4226e128dcff46719254752454b0ec7211d493c8a1c8233fe2d4a5c0ba3d91c78f0c08c920b22f7a381f6f563853d1e45b749f88223229983f00914af0a133d7a8268108f192596be1bb1cc71e858f53ed78f414560279619855f10a6e0d49014923dc920a23370997c8a2bed95)
closed0_8)))))))))))
(br 148
(br 162
(br 100
closed0_9
(br 150
(k 8 18 0x16ee775992eb036069352938e8556e8d8af6e63f396fd61ade4de359bd5c9e3783fa05550ecdf66eb1304c1fd019681fd16e36eb1d0d00c864b3a2486d4967238ac6f159e426b20bceab361a4aadae3a51904deae25390342677cb5c86598072701c094375a88c474560673acc052baccde26eb0b406316b1664e4ab2ab0691d62c6aad0a31a54b0a2eb03ec03ecba198ae7555ba1b05fd7f438ead25296065baccaa6e9740dd60d8dcda72b2028f4d29d01d5a942c83fabba7368553309c263f1b9d490102480f59d8e4208747a4f1339c72129d80d98f200dce6b5b81f68e790137126968428d28f4561d834bca5c664e851f8d34a96b2cb03fa01f2773e9aacea487acb3777)
(br 92
closed0_10
(br 94
closed0_11
(br 154
(k 8 17 0x4c626f0c4ed060b6223f19a1c94277a93019aaafc9444763707278a21bc1c010040e1e37114704f95396d0fba0380ea94388a0d1c16808620e3951005dd640c069d9bca716d26bd854389c05241875cb70a5e00c26539b168ba1d5187825518becef13f49f25e4daccde9e05f679078081d2f27cb882d17d083f0127e48f9399d10e531696c5d2703c5a270bb880a75642d9e6f4924d8b41e9e9d110de4f2fd7632cc7ff156861773c44519750c5b2984e6ef49d389e41c3098cf2071155a142a9698cb2533cb88fed4031283423ad9841c6c04088095c26074f18cae2198dc4bceb27ebb68336b9c41ae0f98346d08bed8c2396c4e7f5eba46bee99a88661d2384c0a916304ddd23879ae6e6f1dd26147f48c1888fe8709c7709a88143fb115909)
(br 112
closed0_12
(br 96
closed0_13
closed0_14)))))))
(br 154
closed0_15
(br 150
closed0_16
(br 174
(br 106
closed0_17
(br 210
closed0_18
closed0_19))
(br 176
(br 108
(k 9 15 0x548d4597b9a52c2ab1c460204c0aae230e9da5ca92587a381d3b20a4c639d9059ca24301a252f3302e256728e986a1319dba55155b251694bb5d2c6e74050086e00e393fd6e239240fda8f6c0866150784c4a01fb350198d44dc3b19cdd3a2f90022f9198331f6700407638d83a0e9a814ed451c4133b64f20eb6674ee330dd8e0fe284d51339a91c6d2c1f6028bf904cce3bcfd331452d71e4de059a0b2f234a1808b25e66948f86a3701fb9ec534c02530a0dd2eee428ae1da31b80a173ba097999be03de40085c0e79354301ccc070b90da68c51b3d0da6c73c9d80700bc85f26e0fb0a4b25d24896149650c92331e42fa36f925df28223078df1d83e8c54416f8eccf0a85edf056cd1eb82099978ec3b6f8a83c026fdabe0647c1f0383ec073a814ca2a46a02688f934061a80c3e1ececd5100ea7238ca942237cd5ae3735f343480b5c412cb5cbc7d7c11c045e9a0e8174c4d62a94a5291fd56cd096945f611815100e47195284401028bc25a501c7fb62b7c3f438bec2302a2361040a6923f68cd3370f23f1a878bd4a0d90eed9c269a80277690740a52218043746a20fb4b6b)
closed0_20)
closed0_21)))))
(br 164
(br 140
closed0_22
(br 98
closed0_23
(br 150
closed0_24
(br 154
(k 9 21 0x17c83c4ff156dc8f069ff25d0b564dc22ed4640ff2c8c55679578a921e589f27d17fd5637f9a982a7318d6e64c6f16432ae2c9688a0d2895e11cd479d81928b18c55e591a87b283fe89ee4872e4c5bb7a47b2a78fa55118a24394c8d262d59094773ef585a7fdb30a26a190f1449e578ab16bd372707076e25a93c76390c43a39174642d230ad4d958c5e6686a952b00e04a714888620f3280d027246ad50a651cb1dc89e27b2831c142abc311488dca68ba298642b173b88aac1799432de0dccc1e5922864df6621295c17b79b9dd6eaa96f6420c88212be03ca30e9bc1c5e96c312a9d10d2a2f65a8b188aa3068b4cd191fc6d2cadb417a593ca30e9556e7d3488cde0583c81349f45c8271250e4ae413d8829627310826f5747968823ea8c74bf4d9748c774790a1fda0cc63146e682ff15d5fa55c9a0cd43c270bcc4c620969db283111bba79082524139859a515394e515b1c8641ca90196cd219334622d06aacbc9ef61695c1d81539dc77188d93d24776309d661907896197b08a5a0d01b685a1508a88dd3eac83c332617e4c207138c27f03bb854b21201874da2d56ca29318afd646f01885ba77b3632b9f)
(br 142
closed0_25
(br 158
(k 9 21 0x39c84f0d2d9143a921274cb2874d8ea21c14bc0f3ecd6d13c2216c14750b0ecfb18792782f4c2f15c3102c69a7ba549f7d6583a772a93db69495055be894a8881637411c82e4f0a8a3291c80bb5cd13f444115a8e4df0b279f090ea32e889fa1234d4a96296d269a85d0693e0d2e859cec713834b30ba7c35530b754f06cc2171189707cf8973bc20e83bc2059daf85f17c1d2ad983605ee164382c3a1702e7d0c3602e06bdf49b3da1cb4d51d86a0b4fbdd020a625e03e7ca25f0715515575122200e2cba17544c56479178644f552b874baf61b944fa4d25ee8c72d8ba629a03350b0702798ae8ec3682711549e1a2f83c36af4e88c75942fabe24172bb741f3e034069f892a8d8be32288d574d317c0d70f3cf86419411928fe86accae031b050909abb38a7c1a062062329aa90ebeea9e2fd44925b3180c6a7388dbe17209b84833d35dfa1b2abac3c122786b9c0c5e49f023b03d2c1282ca8a4db1c1e1d0740e36de1b81f25f034be3707cde0a1d015ce1d1b97c9e7c06cfb950e454e80ea34346f3ee52841ebe2fb2b180c449d07ec43e67c465346b1832810300cb40680c24ca6ea2af024065f17ed5e13bac1e372f82283099f691be4493cbf3ec6624e89a62091029b5e6a05e4f9f0d1680c2e8385e6505317bcb47)
(br 162
closed0_26
(br 146
closed0_27
closed0_28))))))))
(br 140
(br 88
(k 9 21 0x2d0c721c876a1278059c12366284614264a08884e61523076051b1180a4b8e085bb4d04d9d0c1f8b426ce691104a0872748024f42928ed0ce62ac721249410d2496e8ec6c54034c80442d5b146e0300c046ca6a50500c03e4e6253913edba4f04c04079aab214b1ab0904e415590ac69447d85fe291a954a5050070d1b209cb3c8d682a8b3ba6c470884815088e9dc1c21a864421033b808072aa6b35eada1dc240ee61dc042fc9a50293077a9484247568bc9503fc5e4a9fa6c0491389bcda0e38b98170ff8364dc88097e6f2e8383a6f2889c249407008fc3a6d16d18e6cb508e47350a6873ea00a2dea2fbb01cd326524885e07d30d873be7301d46e917b89b87295049520e04b8a0898b6613b8b41b169dc26e20884c5a2cda46e27368b77c69368b5c41c27fab566690e844ee120e81cec56a6c0c4711558b4ee02460db22214d9235a0217936410105899baad39ba5dc69148e6ee473684c1c5aa61780103c89cd557a0501c3790bb88fd208a82d5b3789b8892439bc455a1200e098b214d8d44900e2ab64c1690827d46124a4dea3081d26f58b01cb43f49d6d5c28da10b8a843bfc8542ad15a02070301f221ab130e45a4a80eb4da4610405d2c7374436636984a2b10fd8b556a6098262d391fa387607730f6ab21289b55b0aca7a2757ea721085242b4d31a03fa909ca845290ae95aa16e9b4543b2083fe7310472a5ad12828121314a140714b988c076d4a9eaf8e600c2aab5282aff7412a11c8b3290380673668e457b98e4a41b8193ec835a398b47e0a8df2db4f4dd5f2b)
(br 72
closed0_29
(br 78
closed0_30
(br 92
(k 8 17 0x170bf49204a355219148d4ca421a8a44fd32835348a45d8e0c81504461d6b607170c9d8cd39ad94e5db5f400b2a735f17d25b596096b1581cf0d021cd56426709588a92c090371e3512c9c856283220841682c7118834602d042ea3493589a6758a4c6a29ca4d24296258d42e071ec55cd5609e01c1348694eaaf0452be670962a1ca80169e08d45f0534cb13d99ce6762a0fec0505a3d7d5673091a4cd53a8c84be0974cda67151d801975182a18128d80b4c2a3b05c4e0a00b2786ab09957d02ae50547eb1357d2bad08f22eace61234d220addc42cfb1505e4fb057d094260168612822b3e8142b1595ad174dead1cdb463a5644ca244826ed514b749627ad096b51)
(br 76
closed0_31
(br 90
closed0_32
(br 138
(k 9 22 0x16a480c4d17d7825062bc12e57b628bfd2612c8f5e5212c9222afa720412a1c10275e25bd8240924b98afc10304c817b1780c44e4a9418f31b0c9e612acc1ff5dabd0c72823b1181b0aa183fa1fc1d68f8f423026642619fa3e43290bc1f09af11c452413d351c0cad0cdbe0b80c2a822322d1e27ad1f07c7bb651a5c532d8446441698263c1c07fc5d4208a845d53a59285453230668cbc3d5687db60487c115532536365e11cf4720b073b09c16a0a3a853dee4432804bf198662ce35945fe8b0e45a27cd7a4824490d864a629924329629865074e097b3d710a11f8a834229a41094932688c1c026903a0d11018f6e6ca493d5680326627c87ec0fd17fabcf4e4d401cd45fe4b05e327b118452452090d412d21c8a4f6352680c518ec23d2cff23b41279463f0ff28215431f09ad9504624a08544d105461d0adf8664c52209c848d406115f1c472409e80fdbb5952a111a4521f8bd1c7cc5538a40667a69ad2976a9cbe470f808bc6f9040f4ef165132131ea9d341b0394c0c9806971d8022686e8eca7ae26a30552db6a8ce4d9a3d57847d9343f65f6eabc3e6089c3eddad2936cad47c86d22c183097d)
(br 84
closed0_33
closed0_34))))))))
(br 176
(br 108
closed0_35
(br 146
(k 9 19 0x11991c8058e1ba565c970f007098ba09be5b230666e014a8ee5c84dd2e82d56210f8162370a5c052b8260e3fb0f25c46f73bad31c3e0081c46130f074ed9c3b4b8ae6b0583e552c650465d204541997fdb64d933507f4ca424b0d24d3505fdeb69437c87fbdf00902019525966012b2640205e81a32e8b9a4722321411e817259955a568a908058540a8f95215692cd4151182b5a63208ae94ec0ffab42e2b42e2a7605c85047bc20aea5950ab4c14ba06604d340e492d5a0385654843b0227fb4a866872113b4a958e5c4b28c975a6320694573f8602cdd2a011866f9e564553a393282c15232120cf24d07deab2a59f0c6a51ccf8043e8412405041615258010ab7e8c960be4324b20fd65da4ca138d40a150c81a5505d742b4625c14ec0326a0e054b0685d6832249a41639da4b21ff04d5c7d9a0b6dbc1597ad5a84dba51321ff5290cfa182d338fb950a65194675904d3265194643fe17806cd24498f884524d4284f80874e735afd345282151e816450087a4d8e8418ab407971ea1886553f8c41d0681c2a1ef0cb802273181c5508cc21fbb69042020734b2a09760b2080b4102808f4dc1781e64075702c7c570c40417421e9a2a83a014109ae120858e4cf32d08c43c2a9bb855a430e8a839ad32855be138782b38161d1e8e4568aa5c7a867605914020083c2f008f41fc32e004fcc605805a405008785511a6426d20f508041c1e83c0e0150a6b2a08d20103c0e595d8f4a4dc2aab42f05433b933547)
(br 162
closed0_36
(br 144
(br 100
closed0_37
(br 188
closed0_38
closed0_39))
closed0_40))))
(br 150
closed0_41
(br 74
closed0_42
(br 78
(br 154
(k 9 19 0xf9110becbe24472494f80564c22f17f8b213f714be319304814cc26646112a4740ee787843362d0953a6149a282fd00a8b189adb2fa4c52b2490631d27995bcae5118d640e5f4383001bb21895ccbb2b85a93274c50c3fb4915c3a0088c3fb7303fb18a5a49d886c612b051e0b3c89d2d4794838b2a1a4ac84f04e6b0e0c1d0143a2157118553787446ffb0765c1c9e38834335c82ce41995dc4ba41816e2723ff01032734b1046607e83f259189cb290ff10a0c2d068c53e9b861c6ecbb39618488bd8c20fc4c11ef8ec57551ffb0c44a109e884a3a1f868aabe2d53a49631fc446377898aabf7a3d85fe00d081a6339a7c38a7576221fd98c87e2248440fd26a0dca2ff2ff7846a10c3cae69f15cbe2ffa90e58e5f509021bb7cd2f1433e7119854150688a477a5f4f05316bfed5c0586fbc0b148697c04711d12c4c1c49548fc9e790697c4f08864145b130eb2b6807e83fb0099585061a26dc41221459648a499649a090d0983a867b63034c64f1da0c5443398556e61419f81347e845257082c423717c9426d5d814135714e571986dc475bc5f9140d1bcf10812291503fb108be4328feeecdb963913ccc8c71048cf148d898849a5d9b416131ff80889e23b219244927e88672be00684865f3135)
(br 162
closed0_43
closed0_44))
(br 174
(br 188
closed0_45
(br 108
closed0_46
(br 100
(k 9 19 0x58782ff109d846411621e17f874ec21018f4e5295887eefcc4a1d85c1a4fac4364a03d6a06830891b8816058f5a516d60be58e2303fcc059ddd8d60f15fcc77ca0d95c4a1a63d527607aa5064634a0daec40fe270c8781a0c7cd604c3cd623b19d06c1711da8761742e3e452d9a48eec853f9603613088e53e890f0323c2607b1d3e4103088b81e07906ed3e89e101b0f20b1c0c22324360657734f8f40ffa7c326e7672a35ac6a9607b77e69d35a4803171143749177cc062ece92845348ba093a76036166e0d2e84d3ed6861ea740f1d108760c43c75761310c72bb41024867115171362d2103c744f8bfa420a8e8ffc724627c54141d588430eb89e84cae08c8454e1648ec15bc1e92c3b4d9bc692d4318eec149f1e84a4f9646a814b37a193f763a0fd899e17316b0c4250996c623a5d03c1a31550b2f032250de7d8e44a084c5c0943c75bc0d8fe48fd03fe9f168c55592760c4061f1741f3eb11d6b032862d478fe261744c5a6eae04c5a16310183429164726209dd80c1ff80c643c0c42c1a3d6b03cec31c737aa854ffa4f85417ae8af121603024860321062795d07ac4460672c547664076a67dca5c8d4c56227eec0629218d072dc3609094ba5704f98539f0a9cc7a1b2ab88369938bcc62762e8ba166f6b06c462108c99298763f7ae20946ca623054ec63e62ec1b7a0905b58760b358ffa6f07cb4f)
closed0_47)))
(br 88
(k 9 21 0xae2115c1621731482b0392c7fd219260cda03dc44a5f01c57420911132dce2734d95c11132e8ba5728a188b748ccbf8ab515965b54c13169c4e645088a21104c5a27088ace6342b056a633110e64d03de8acb5b48c0e9d88c266222aecbe23154bebb2b87446afb0576243049460c3f61249a8234ee189486042228fef2998dc43be4530672f64e9c403aa5d2964d14c6fa95f1798f348767274b2a21d98c2d1e9642506a780d1b5af783116834c64eeb0f5480837270383552205647a3a4f230023b312b08c76079e4363d0105898b2c915912230d9887a865d4517a07251156a4f2311104010f118741dc902c03361049cdcdf150cf8173ac59c024f64a2af84f1b0bc3d77db81f523a450ab785a5493dde1163044ef6354c68030e4b30514058df7e336303c2a0b0eaf83e42d22b14965908c3abf6212cb30ece039e4230081c3c1d39b798d460e84038342f764083c560ba119c7b3a6dba4a23d1925ab24944812a78f4ba026f09d08892d1f85a3f5383f6a23d05c92cf3a8603404e66f01ff9284f07fbbc3404452783c2ade3380492465a964162c82c1fe8d62ceaaa84012f41675178c2024ba207e7907cce958aaef0b4d28a0b130952e670a8bc2fea5e749e5d05111a20d035a2794f54808ac262a49eaa0ac623f40a9d386ec13c3fed101f61f1273a11beebc912c47e9cd3a1649228162a0527aa8e7012282c9ec9e114eb253b9f7dc312866686726014e69d1993d54478aa112c8aa1739be5afb69525489c8621a0c94c65e189581c116d0b40a0b36aa49324ba5061a2700221bb63717b9f)
(br 80
closed0_48
(br 82
closed0_49
(br 90
closed0_50
(br 162
closed0_51
closed0_52))))))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, true), (172, false), (170, false), (168, false), (166, false), (160, false), (156, false)]) closed0 rfl rfl hr hb ?_
  intro q hm
  rcases List.mem_append.mp hm with h | h
  · exact h0 q h
  · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4.result
