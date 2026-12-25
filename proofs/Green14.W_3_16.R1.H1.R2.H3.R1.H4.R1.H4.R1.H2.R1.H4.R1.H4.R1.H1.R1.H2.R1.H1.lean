import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1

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
def choices : Nat := 0xede7dddcb4ac9689888482807f7e7c7b7a7874726f6e615a413717090100ebe5e3110b05030d07e115041f1de9d90fead1191306dbd52708e8d3d7e61b0a2102ecc1d6e4cf0ce22d2f2316df56de0e1214c535312bc9c3c7cdcbd8251ada10e033262a284aca4b39181cd2ad3d24bdbfd020a03b291ed4b93f6c2ebb3ca658c8a5afbe2298344c30b89caa32b52cb697ccb7a8434638cec445b367944e8ab1a2369ac29e50774787534db2494091c64870c071519fbc643e69a4a776ab3a856b66ae8d6ab06d8ea95d445f63ba555281629959a38c687d60868f9d546575738b57a18390429b5e4f5c93925b7995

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000011400000000408004000000000000000000000000001, 0x11d5048000000000000000000000000000) :=
(br 140
(k 7 14 0x304f9c123ec0f93ba0c1436260392c360392c36262f93e5f406904fab64f0dc06829d4c436230156cb2279e0ab540d314e83981fe159d12c4436620701fe0a84ac89968ec1f8a87a297d1096c194aa779404b3c629d133e994349e2d6f)
(k 9 18 0x208ec9903be8599769e48c68f1b86c07409a652038bfc7f3ce794e17fae457c642835667f01dec7f034a44e121ec4cfe892aa4b8d2c1f479dc562af18279e36fa620ab4c86c934c9ec94b89ed72a9a65ff0ff90c2a5e0a82ad3f36a838b91564ac87f0486cb22ca544e9222c1313282f7b04966353e8d812f4defb4038aa4a559e8218855a6aa07f5a79264b4ce325b3c4e62658d888996836370987cb20bccb25a60166426d3291f46ff8f4dc36cf1449fd2f88c0bbea583e3622d7265a63f01d8c0ffb931278722f03fc6588ae41d924f2d5b33c1ff1680e3b158fc550265854561cb9a791e169b8ad2a105242b1df7a547e7a4b972229503ff52bf37e8fe4f4cb88062b27ae4a42439048c9098493caccf19212b2e62c81cb7741f4acdc0a01a7c5772350d9882a14855dc222b2fd2a1114a081115868c4fe364e1b83f0d814c41d96038241d8188c466407fc639738cc964a49eb7d2052093f052a8027756c561a35205c62b6788cdc0496637dd24955f52cc40b8284406e1a49313f679f4a456018acfa3509e9004d4989ec7252914c95248bfec0ff4cb896856cb2d8b53c2b3a2646cee2718ba47a168bf2bb18d699218e9884b61a1cbda313be9a5c270fe86454a94a84437d8642ead4a938f42439188445b16b88e90fdca8ee2704ae45427ea6463a6520c8c4659fd521fb2d98ca51b3a4eb242a168bd23a6aa1be43915568dfe0bc56fd2a714f6f))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000011000000000408005000000000000000000000000001, 0x4000000011d5048000000000000000000000000000) :=
(br 160
(k 8 17 0xb86a033b8ab24190a8c41fccf8126a0fe47fe032225f491e8c50ca90fe44c771e83f23be9259e62b60e0c45c0e771ca77741154822970ec5a2e24a0c2e062a1080c1c352380e892d3d0b60e6717ccb889f64888d4434b81c5472c63581b8287c1a41b510405715b0541e36065210c540f569c4a40e9e02a067d1a93d24e23105c17044536a06352796df82e18964073d268189a074f95)
(br 158
(k 7 15 0xf89c08848856407f0d0221091fb98ee048445a3f324d0220e290fd024f1a40a772c0b8481c9a9d46cf8121307a64e37384c019dca43eb5bccf0ee27ea083877414e9cc9a1ecb4f024228d4089e11479dcf403fe8b0f4f4ba68420f73c9)
(br 154
(k 7 16 0x16c17888ac05499f56c34ce8d108e25b03fc8f913a740c4b6be9d3710810ae76c1c5a711f10d3444071096d021fd2041fb13a75dc53a2c97a507049c4520a4dd16a541569dd9c0c1c622be061388635662b231dd4a8d408f412048f4865613a04ea672fc900511ad948bd922341a42014356c7d9f21838114687a5f4fcb90c1d4aad2b63)
(k 9 19 0x3eb915158a42f0b25f0a8385c64019f47c07c06b20f0e5f0e22a8d15a68885e6583f9033786f17ef68a82a9a720ab982f4683c0908294599462066f398d4211262a0ca69cc0c6a3981a6f15112061f0d9883c6b7f4a1f47d3e2c865b607d9c4230643c0d3e2f80d3f0e222c819cf0d884193aa7f4fa44904367d932b350460f033eaa5da720e121dcb20b27a3ea7165dc44088c4327ab93ba940c2c8ac342b388c8e67c193b8ee7d31019a83ad8e60f03c421bbf04211379c41ff85fe3632c3318a9f4230184629029f85e291b15a19380f65a0b5c434d0a82e151c9a8175fa1b9a789e0550206351596cde4f7101fa0cb998c0b89c421a9f1a8a4decb712d9d02fc9582b6e8cb649b3a1267015173182807948ac9f3a8d6ba04b3bae6498b47f2edb12e2b290ac3fa67179bc07819bc573a4e2d97d3e8d3b9f41eb408a9502b3ed438210183b0c244e3f89e0f90781e054903ff025fc861e5b024174359a5ceec4079085d1a4f3f88e3b07849adf4739dc9e76a71181423219bc9877d8dfadd138493f5c23588b726529b6cc498287d6676b256037da3a4cd6235383cac24ee274083e2f07f44681113d04f10c98ec3fd2d9f49257964692f02392d89c0d958481fd4f0ba69b2364bf3ae4309c1210a342e2b296ac4e2d5916c2e2d2f972a41fd33a35024fdd73c9))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000011000000000408004000000000000000000000000001, 0x4004504000051d5449000000000000000000000000000) :=
(br 140
(k 9 20 0x3042f903e41e830349609278ed154881a0e392788c84091096c9e084365b8f071125b4b018f4364f8b49054028afde3d752ac407f232fe07f8e46ab2b6258063fa558f4c019e84c49064b5c862b6a507024fe67458c46c0744a78980a8e62c0e833052424a53181c071cc19253c3cb419ce4e6d36b87eb22a0bd8a84b10793c130793d250616e3c824f4187fb165a316f04736d724731208682edeb607c803a08c56d8a832d078b61880cde6d0fd8620f508681a9b1f1b1f94a26879fcb69f9e0674cda596782429170385a1681cb2b631e988834c224d83308f437163103e89116986c5fd86d344cb4763f03025a669904fcb60b88cdfa0cf9190ded0220d1b41a447a972d8c58dbc5b18a0c06a11de59969e01f3d966f27a85e50c4f17c82c33d063a695218114707f4211f0d9fe431c34d08235088697c9e2e0b5a67a4334c4d03310b4432e1c96c97189693e458c55908f46396258be7a1b148e6a9658f90a5f0fb2c510b8241ebb44f4d2a6201a852b869a1896d9e21771925407d6c36622d1119e7a821e8849eee0f83eb65fcb07061e7a69053c2207c44c34d09134c401ae424824f3b8383d07ec3e83970fe4974d6b99c644f630f7d)
(br 104
(k 9 20 0x8626029f95566238dc371c8190206a2d452c3f1a8e5dd72044321dc96c60300c7c7f2dd1c839fc0f8490be4464c0fdc096dfd2ad806a5238d40a4b00ea50f1554a5287c49eca53f10dbc545f6d9acea03ce4ea5b9f064e66084ed4b6960f954931cc2f7f4a06038bcb66a5a00e17112aa9454b7720b8a47e7b2a8752d968569534240e41c52f55b0b679070a83cd47b4bb7a359c0e49b4ab603f42417f8b5b6a51cc680e0282d1e9245424f632960390d07269856c128d0654a0946b39a8eb1e90c46269756955bc6c0f37954972fd85866300a322307a48aade19c64f46cf60d8a4fc3b4ef91fe46d1a032d0191b2d96419910b8bcb4258daadf97fba3fa5270c6294b0a51c3e12e4c3e475b0d8375b2586cf4a72383c372229c3d1f895587b5f07f47a2d4ba90be3901896a70bec2f361240b3c6d543c98d7d3e0feb6c0601a1dc87b4b1f8b41e1b12dea1f4999d5403b9049a81f2587fc3f92192436911e83dddf440a97b41526938f452854b5823f136b4fa06550f45a7b06cf7c677569554a07fc2fb098552677528fe41c1163e6342e0acd4a0c6c2a2c152ace4cb46155bf0eb0497c0c6a22774335c1ea1afc4c17f86cfcf6e302731c0aab5c86fadfa6038925397cea550701cab5a2ae79bded1a0a5574c060c89a37f9498c9c9f17caa0e2a8dd720601b7864242a8a224ae422ea96145a6190fa2d540c244b698d84692d5422364d272d95)
(br 100
(k 8 20 0x3d8f68b509652467c99c42b5936783cb406e4caa2b5a284b2498b46cf62a863f3e818c66051a59210b2a519268e41fd273de48ce0bc912fc89e0724beb60e4da2f0bec39088221737e9099c0680c45725f044720d8ba6848962d01885cc1645e2277338cb0c2d2180d8c465f2715026cf07965248e7281f22ce499785e940bd9e5aa29155bf06596e2205aefa21269b4632f12c5fb3b4ee4f98b00d4243037e626458fece2a99fd45a17aac84ef26509d896ab719f8ae980e454be7355430a5a655bf649c53c4586c49513e8dcb451489645ea10cfb124879553c4695422a24d8b6446cf609c91363f92a85f613d395)
(br 148
(k 8 15 0xda8b5388c119083ec90dfa0bf684c983c5088413926480db2593fcb381ce4849df207e846a405522511ceab3e4c1e3239864ce52192196fe83f642db0ce2f4f8c8ff2171b270b60939339642de7c88b62ca6c9f9e52147b44e5e0d96c02326b39ea20446d124f2d8e4dc258d93cbc4c4999e2d627689cbc8d1a93c5cc68d49ec79e590fbf01ff510228d1787a4c490bcb20ff9d43c0ff9664c4bb3ed31908cb515b27839da1fc91c127da1f14cda89cd2247bbd32d)
(br 152
(k 7 19 0x11c226310c1c4c9e419de4cda3f01c1a81a27f8fe57e7f3b75c065a3f5380e2d5991888069a7700ea14b279df1954a7046a7e3150246ff1785e354d0ffab924193613419c8182cfb64c26221fc839695416b241541c9f19d826c9039f902036095592077dbb2549503a248150a240fdd72df190c64b05f542b3bb0a976070a9aef54496f8d92264fd)
(br 144
(k 8 18 0x8ea71322c720ffc840617ea2426c5b55cf82b12787b11508f6b23d8340647c680b868889cbc28f9a2c1914819cb8810c18897c0d191a87b0f88a883a484b1ca34c22250a68964f032a14b3093c7206a34960fe6936624b8c39338364e0440c262c0b98dc6223913978cb30d2d1af66700636b509bf16a3d4486c920f47ca296228d0e4d41fc8d436320e1ca789968173693c4c41044e6894b1393c549093c37167689c03048da249e725a4593d562f0447e96460f8f4ce0ba7d384b3a8b4a716b08843622012cf933b096a17e92c7f82820f26168149e7b2cc3a907e6c3260eab36aa8512a83f66102e477bc12d278fc1083817fa2436123f0d01dc6890d42237e908fc4e964f933b1da67022898b33a49681a8f2a8210d46a481b260e4f0f)
(k 9 19 0x4f1fc4208654ffbaa12f6184396089365c09e7a440b83fa9bba10e5a5ce407a72c33fcac0a84415c9553c3c811e8e491408630f9086cb64351244410f9f4241a1b0f113b4c7721447a27ee99c3c2127e58922487a4e5d2aaa0e0843cb6170b62340a88125b910444b8101c243fb439178210f555c8f8a27a40939fd6433d5487420a23d3991322552f8133a851b92324fa41910705a92103262d38979b4449a550aaa1c9309c42f9d511aa1c91681f04a1046b64a43e5a93113b9f41c7f558327c992950bc553d07d82d85cbcce8d50e4f79c45f3b9541c5f64a81ccf3eaa942860ab02371df180f82a1c9790950fd84d59b964c7eea2dc9083265c9ddca5f63125545a2d8b44b16c1a887c1c551445503ca9684ca4292ad0e583ea11ea551a1d8140e237cc7a965535926b61316e4ac8096b3c7263d810f9e45a409dc7a17a1148aa49b05f49b03e5825a02bc964234b4365f113ba88383217bf0170c96c58325107ddbb7b)))))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000010440000000408004000000000000000000000000001, 0x10000000011d5048000000000000000000000000000) :=
(br 140
(k 7 15 0xc6290f874a6cf6e80b71aca65ec0587454f60d6f3e8521f20807d8098f54866f0f67d4f9ba3c179e5a318a4f63d8280ca32303f39e2f9ac460d6523a5111e796a49460b02c745a0c8f5020105dec58b3cbe025a11597f0ad326f04be3057b0d4120ca64146e5ae20833e86a242cf67127c9b47e5b31)
(k 9 19 0x2b3f92404948bc63c31cad6325510c06bb2ed24ac271bfd4c3a2a082b21daf0520dab0e93c562f0b1f8161660c2a2c9cd92110b4cd7822991593dc5e4711f9f49e5bcb0af3f80807f41fe021705dd9465601bec185e71248021d158a49f627dcbdd014a720c2a0a170101a0a6a0082aca06659c45eb67d004150e8ac142e7d450be02090e81ff3b8bc3a2a650b53e9097523902d7c51aec2d920500432bb5581005ba991e87c242a8292cb637059484b649542c55ec0a8021d178683f614825c4a32b3a45e7b0549c56a614d253c140fdb4ca5305d192401c31568205e9648e40c3f3ba0c42108fd93ca1047e2b108ad682a2b4f231562aaade0c8160593d24de5e2642a0fea4e48028a73c5e5d9bf62a92f6059efb900b0c1f7d20e412520fe8651cf287c49cb2c80bb4208b2d6ad04a4407243d4759e022f248120a41fa0200a05fc1fc95913c5249cbe94cee8068e9959615084fa0b2f20447a4f60a9ec9d4c1be72ca60905f73214e6597d2e25a2d840bb824170e88cab1194a240417353f2df49d22a0242fb03e43e49e903055bce90ace93f83fc0fea9994042b35379d2151f2d8b33f2884502f494434810a9a96cfa2e00a054e89049ac6f1f87c562a065567858522b408241d3fe42b0e84c5216a72247e125b01119b20083f7020632be8de2a7b3707c371184a2566148328f900924a20680d4c54b65a0b41fb02c7b4929bf99454fa5b4b31))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000010401000000408004000000000000000000000000001, 0x10400000011d5048000000000000000000000000000) :=
(br 106
(k 7 16 0x104560fe9f40422950545611049a67d0104d22dace3db4cbc7b590b012565924b782a7b2c9249440824eb82cb2c96891153db4c26699f5bc7b0a928fe432c96813378ec552e7d2042a4a2dc739095252ca5cb4f62bcf)
(br 112
(k 7 13 0x510b1bf8cfa17a34b411e6f13d3150885c16ca23c750b1ff18ef05d7b4e04ec05b4cbd562da64eccb8e05da66705ebae4220a29727c9942d72271e8446c3b1f0903d67cb8e4fead8195)
(br 96
(k 8 16 0xf6a044c95972ae919dda2508a768d1ac821f7f01082890b12a3e45d3aa1382a89014a821305f4744fa6255729121a08482d9407f4ce2a3d0e88c598244baa6533823e474df2091bfa2a1621a2809e646b29fe5437d91644e415124fa4f913ec657884c868a0b909151303a36927d4104c09aed85d23bd532859789ebb2d52e04b7494fe1b950952f2240a24362d9f4368141010ec670bee5c2c8122cce782fa93984abb814699444096b88f933b5c0d138245d93e5d256ee859dadd1ca28ea0404091159)
(k 9 18 0x1b5791ea904c3e1b3a80cad94012887cca2b08f93b8ac05e4ec3b0569e46651387f43b15e3b4c0ec6cd6fe591585f6228989495219761512d39ac77a646a04810493c5639dd152671c8d826c62a2e0d964ca0906c761c9958c340fe837a67d4f1649c3eea6199412811c964591c9ac3e6d150ada6151ca7818583612e985c17a96392a4909c09f41785cce2a1269b640109024ca2e05829322b026926515894762acb04f4d3fa1a0a9f44a9524d68671b8ad2236731e846390ac2a1fd4a808391be42e2a12128ac4aebb2c57a63bca24a5da63b077a66d0a91494569ede32da6deb67383602228bb2c22266bd2ecb7d03e0d37d5874da15895f4ec053e80d47e86cf322bd42e2a7d3bb306c0104b6532de118144a1719cacb26d3b004fc159be42b4f2c9972d24975784e391787c9e355dc8f917867050f958240457f28bc3fa05ebea4542c810841fd1bfce630c159c67d904c240939154ce381df762ff972a27aa41a018b8270d9582404172bc3e4f6707f42b0480858562f0779737d93c560a250f9d9ae6d4c9f82e39098ac4a2f00267436dc7ef2349e2b0164a0e9b5961ff1d9fcb6fbbbd227a65d216c052a09158561699ddcf))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000010400000000408005000000000000000000000000001, 0x10410000011d5048000000000000000000000000000) :=
(br 158
(k 7 16 0xee450589a8c4504884165a03a120eb9f29320ffd6a99ba49298b46ff179972c2f0494d96b931bf9ae13c1fe3b4c9a43fea310806129e87532697d6580ffc694c05f294c3e02cb13cf5333e3f9bfabbb901fe3b4c81db7494d21ff25d7fa9983632ed96d70185c1da373790e4789f42c22530fa26112987fc240b0f1130b0ffbc80b0894c2403637f31)
(br 96
(k 8 15 0x3617c18f46e11f2d91b8990dcc6a354bcca452700b0107f4ce19148990c0b21eb9c80eee898459631b3dfc86154f38c4510826a90e92476a305830d51a1a807c829058421298081a012746d18010b2989c371c90898a83837e8a43fe3901c1b17b083603afca616020f818a9888f95cb5c1105a7c420160b1e1f109a80fd3959cbe020eb2149f48d08804840701fd0884926ec621ff052cb0a8d8c50c6701c8402315999)
(br 154
(k 7 13 0xc6731c97d02425b10362712dacaec2c41c324209ca4322f0ecea2301bb8d882122a1040d9e7297c070610814010be020a115b01a6f038285f01033b022421486c2b2e463e8e4ca5bc7b100fd63a34520fb33abd02e2f201c54e63e8ac2a123d04612153c87fc39abfc1ff5b5318c530e4f51c948bc8f92987fd6c41ad86c568615048b6095931)
(br 104
(k 8 18 0x15219fc1fb698402bc803b615070720a1d5380402a9d840c9cc6e2a067580c7e0fe80af806011f9f47c4c0176cea63010392bf492bec217c894550c030da3f0d0f994e456731e44403b3e604613943fd665015905f06a241fd010507202293b82f3b868fcc22e2b660cbf8582a3a90c14462f59817c57bdba6ff0543fa651a41fd328f8580a230c8d886fe4e3ebcd9e1584572a96e99ead530700c0a231b8aa043504c2254a983f0d7c42c56ec3fe0f80a251ac2cac2bb90026e22b22ec36271a85bf84801cf6380c267d1282c4184cfdc6b1595b)
(br 200
(k 6 14 0x48ace6398e53c1f8ed3d9653832c8009a7c58e213917c0a4e638047a1db18bf3e1b494d2b6fa5302e161e9ce8c1be40452b256077228083fac7038f4e434ad875ce0c569ef27f)
(br 176
(k 7 14 0x2e46ff00403859fe5722717f80e190e804247a5c9cc038342fd150b1e86a111e82a3a41e784dd817e8a8ace611138f5e41588cde4215882371509024d203fa023520a3401051511a0115e5568589801db1e813048847b0669bb0045f1a8764ef209150ff8db1e9a65d6c3d1a994069bed5a5f277f)
(br 184
(k 6 13 0x511805118a3050f844acdf624203389a43f962b3251f9f51f62ac3a4ac715ea9a4e29e0ee0362715b)
(br 192
(k 8 19 0x1b6590a82a03690d4ce40a7cb28d5d854361e8551f2d28a1281a01427b7765f36d1f306396ec8f90f88f96399cd4542c3ff8bc6e3f0f8823f230549e67030b2671502c9fb61d057708f9318e9f43e562f87fe16da4260b25004d257b441fd094a701410b0dc8477c9dcf60c358a5054e1719c1fd05004692907f40caf07f71c0500c6a1623184edb24200acc17fb0b1c6cde069b41fd0e9f8a94e0abbb1d3ce40b02c9476005047e17c2c160c569ad2e3f291787f3be5dc69b9379d8a91a2907c1f14f983ec3783eeb4ac9c158a4ef622cc040115acebc170600964ca670315a0d368bc7e2a03f53c5dcca706802d90b076234137882d29e37958b103a7882172b7d11102be15b47647a2c9a4692f858849e722771)
(k 9 19 0x34249e3f01a8f6b9093c923f2e45637e93e9c772305052060d0093c232710a087ad693c6e5fd184158068c7e124f5cd38d84f13928fd145f3b9ccc60b9cc3fcb1aee7d7e039cc4ee52fc682b37da3c5d98c148a6b46af87273048351bca6a3a93e158650a6b17a7208e52faec1c59ab338e4ab4105013948f0681a1bbbec03ca02907541c3fc91f2775c9720f566a803cab27880e438328d7f621380565b40c8d09ac40236b547e0675354147c19dcc6b5637f8e43a9e1603955874522b0d28d842cbb3f050a45682029146c09fe4f390e86928a361a70fc8ecc064d2ce59179940421279de0a723bc7e42a3730840632ba8bc9c0ac1f24a4f06c7e9212de0041c46119cd043e39a3cee4515fa1c87feeff31a04890917c9c340905fe0903b0834295599d64671bedda7202075fc569e0a0461fb0283e4e749065a456de7613c041902dde69016320113bb07399de17ebc1fd0b2185ff3210e6ee450da79c82f95aac6ff57828fc24a1b957ede076704cbc2f4082477357fc7)))))))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000050400000000408004000000000000000000000000001, 0x10410000011d5049000000000000000000000000000) :=
(br 96
(k 8 19 0x1224b9f008023e0725f512287c444e016307a91178a464910c8a49c196b81fd708514aa37f42d3fe039941fa020041c3a1d853e604a2474ca322f4b15042e640a140e0a5cc7c2c231e816860e92c02e7ae009c40e8a10dc892015180fd3d87f543d0c8fe3b01cf113304e23071784463059996c004f64e0e331e994222317a58450c8765cb5c43e62a0e0c83d22845ef3cccca2f1f245ccd4110fa0427cb88122a073100fd0d14ae41487c2cccb6061099c024189601519d87fe657b188dd63108c42a7b17dcc849a309651491089f2661ec2fba39903d33cf328a45e1fb1227a2d948bc490111f2955bc14864740204b28bc413cdaa0ba307d1)
(k 9 21 0x18c0106c187cb63bf5d7203ecad2e65248ef93b00502028dc7e0e450e81923990646e7207c04d2760dd1476ca4227f4d94b08c9c25918147c6d5a948159f89a4994b544aa9725fc9b4ec242922a9c072268fa3018eda4fe09e51bece5105026a7281ae535019cb1841069bec26d1019394e27c9fd1e451d8760a031f2ac56073683e00f19daa858ab3c3308c06d11945e3463c3f6011db9484d13a893c61cf285801ab1d4c2130b5519c66028f4465615eb867008aebd542454b6b16f01f0931914cc13049bc0687caa97198942c1385b78fdfc540b389a56cc42ec16275e34a0c16490d2275f1a41693eae22584d021db955ad2719249ff388c47c1d86882964eb61f81f60f858c4013b12207271c99c146915f21a80434ce6f39048b8a82a0d502855b0ab1bb47a1dd6c2671004147ccc97199463302c4da422244690382f5c54224e00577467a29d463b152d82a312d828444a3e3204ffa3188aaa8ce071048d0aa7f4346f23e45e0eebc6223e774663b8053fa1ac6048bc1286a35d47c12a8c660bca3d997b))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000010400000000408004000000000000000000000000001, 0x410410000011d5049000000000000000000000000000) :=
(br 96
(br 104
(k 7 16 0x2e4a63d2cc4c2fb0447a0533612496617c06c206d14a6ca261847fed98261f599385bf8b301636c2fe2555150b60a0721a1b599f49f216cf02d9e19854aa2fb091292f87f4dde0076c2a66144cc44aa4f97f08309e993e46a977102d24ca9943)
(br 100
(k 7 15 0x27824bfe118dc4aa322a3c48a484b28fea31093cdfd01a827504b29543a72084364b412287b138f2f01273138643a33152789f9e19efd4619650641ad19913c4a28fd412251d4c8bf4ce2860939e66d323dc4391b925fc5e4f5b)
(k 9 19 0xf517e0852812f8c1d51d251d9c74c1d83fc6b9388c010b14d186a270dd043e7b1309c7ac60beda227c81f60c89d125de98c2296885d187fd0bf576cb1e9ea0b6113017460ff8ed4f5447caedae533082447909ec1ebd85f6d149298122568c49127b1e85f6eb460c804a6270a58ce6211cc52699ce1fe1b0c83f437cae4520109136515f66514cd305a468f14a32887c1f1e9441fd427059481246d1a44766339c480d05838a5121488d12264f491d14c1604607ea9e98a52faa14c03a61934c2fb7514c52017fcb2bf80e99299546501264e6d300e38098f4688f90135224c6b94f67194ce03f6a042900a4502f30d9fc0f98cff28f90b1ec160687ac223e5944d142282c36022307f4320d4ff27b448c279808587b0d490046f824482c0e8c6ce383faffae02d461ea46247b2902cff1e07f355390f453f314f2cb91eea994d30c89281759867c4c1ff0643d6303fc0fb3284e0ff8f43fc8f754cafe60807fbfafc0e165300a829226023fb6453478c852d91db9882ca9633807f808c3aba6811c8ed0b7394c8a278e03d016740bf83e47c914ce72494f2f150dfad70045e7a1d0c852397301807d92587e6671ddf800899257203bf650246fd0a9da7a1497c041f01a760913ec94747f2f38e99a6713dcc9a2072161d6115658953d9e865180104869f40ff5325f154b265ce3e4f2ff9a6db4086b44884340b11a2442962baa31b6c220b4081f0127b9c2087c1283a3738e99c4a7113c4a26879e0d6026a130c2a3d7190733)))
(br 144
(br 104
(k 7 13 0x18200e0363891b8fc2c4cb9369ec1ff218052581a368913770c227c91f617d9bd8a26e30b016273b92c611f8d8995a4831e08dc3643e4af9009bc061f2506c5e0280cad244c038a4ce4a1ff1bd4d9423fc2c2f87c066f598587e17f9dd66c21f94cbf91842c9692005660db085aa89896675c82c25bdacebc94d3657f)
(br 198
(k 8 16 0xef9298481fe2a938aa02e088c555c88e340b4f02c4a00a8cf6793b015ac47aa2a8ab1a4f2ff8f227629ad463594b0b3866293b82704b552c9e4627858e852231dcaa4f10a24557b04e1f97699dc0933e3b642c351ac46d9c7d7f3391d44a6cb1cab464089c0126fb230fd947a24f2ab3d580a251d31caa4089c6587eda24f2ab3d5872bb1d2ffb783a9dacc7e2f87c1a3ff0b02c7ede02c1ab31f92c142e249180b6f11b9d062159a3edaa265e0cd7237a3208ecb96b8ec9427064cd2e08ee59dbca35365)
(br 118
(k 7 15 0x3044c36a24168c7628c6cd63b4908ada0d488422301c780a031194e235aa44252476de1ed2d1a04e392fea28bf6090971249a7148dc4c760046649d710c36563d86d320fd06e9c1f090506e261587fa7b488dc14de1975024338f24a246ea70325)
(br 112
(k 7 14 0x160e178dfec36f012190737d389807258d4ce8a6f3b05d1a750081fb37814961f0142ecf57460142c2082c4dbcd63b0413507edb227014ea3de52f84c34172fe80b814ec8a130d37b6d19c825c18e4dae3a355)
(k 9 19 0x1e99c1a1a864856a17f4ce011092e2408566012fe9192c1fea2ea8fc230054e890f452893183e9d582f9a8f452008159f4db42318c4712568346c2321338e89655918670e9180c5155839f8da5c87486c333f78d93817008021be40246330b87a367793eb8572e0e0d68fd74b028e856ce12038ab093493e9c096b166ab338d81fb0daacfc9e461a69cd65ca349e46771d491e44b07ec8c2e551063fab06a18b14ff81c732fc8ce0d432a87fcec3597fccdac10685f0f918182a919ac146e1234c05820da706c7e922a9d5823f09c7e090d3b0e93ce4790dfe4b228e5d60b8253c61aeeacf2af550e81c0285d7da20bfe86395517cab4e5f91300455433b0a4453584c1451b5688ce35076ce4e7aa15a57cf30a4260a3f10a07148291a264babb32e46fd3c98c3569a3cc7574e02914424b024322714a8a9c345d98d7d1e0d0a4360a6b1d17c29139acbe0e060eda233002333f68b683874063e1fa3c17c3fd602228682835b0d787dd63f750a54e3f170183fa068e9cd18052cc5c514b2add68c430ff8bfd51b449e358394e72062783e072791f617e5464fd1a713490b13c0082b449fca519ff2b9030123227159460fe80aa8764f13c8dca3a3687403fc644e0768c3b8c8f44e1fbad279180ff0481446ea170ed06770ee3c1ea17e83e48a3605a305a0db5559c4502c8f3b80a510b27a4899788a01815b4ee024422e108280a2f37d868746b9dd454e025054e2f1705da63fc9dc0c1b098bc122105e502c8a774f146618f1a746616d55396f)))))
(k 7 20 0x2d967b17d85ccb23004d212b68be4f6703678f60dfa0138e992b2c2c74ca68365d18dc9e61248bec26094cc5c4f55b3c8c06fe06b1cd27146a05e40985c167da30192433cb0cd5afe349c5e49ede1f416034be1602c047a06231f8c6eb3e99bfb09ed3249349e4c44c99672db7b07)))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000010010000000408005000000000000000000000000001, 0x14000000011d5048000000000000000000000000000) :=
(br 158
(k 7 13 0x190183fc07fa98443fc93ce41d01fea6117f3c800c146a120e01c2e9f94f3f9e67c350d675178626e0221070b80c410ebfdc84f08a641c3a350443d4f7f630518589c2e52028fc740408226a30b290359)
(br 171
(k 7 18 0x17cb69d10b6c0a8dfb2e9d077a92dcba74df2b901a9d138aac87a1d87c91dc3220a74547a73353f87a274eb24088d47a5f00ff2f86b894c2c3d649a56c1c3b94cbe0e3b3e1e844be03a767e6402bb97c5e270e9c808858c826d2066d805251e8c45582858b6360652268155a1a42a071136b88d2c9039d9fcce9d0f4060500da4a41103a750a3da94f)
(br 142
(k 8 18 0x24a1ed845724fc8240b4f801db27db6350b08d78670e8076d0cf226228ec361dda88e6b01ed43d4e2e049a47a1bad86e6b05d58b676184da160fa700e1641148d9dc0909807373b9ad0a0d0b6799e7f039d80e1736d386ed40c6b5388422093b8820e3d0a4d6a71d818e5d40da08c230855053fa1b8fc0741b50dc7e159d539198edb3c90c150697c5c46218544190c1c2c2303bb8173a2f919c360a894160633c3c4a71058ec5c4938948120fe61488cee450e81ed4140ed2f767f0a56a3b49cf0e81e1dfa2f9248980bdb43072d02d3a11074d9113701c7a774e99c2f520796cec1102cdd523b25c9)
(br 154
(k 8 16 0x649346fb79ad473110557c03b2454038e018a44f83dd93f2590970711a48c43f108cf49bba32c889344dc90cf3f7980c426ec753090a65f7980854e2008fc44533a004220e390e8a4e6002293703072066118b6c8c3af20906e073a0181db632590920f9238924b25364a743220a74a4156c13fabb0701064e401f203467d090a8108a838e446532de38120100277071cb3ca746b5031724d493c882038bc2ace865bc91b)
(br 156
(k 9 19 0x154e371bf42205b3cf41bf55add08abc047a434fe8ef6a0e1f8b40a410646a110d0a71b449be404790012516908821f0b01f0b191be4024fd4302e76bc010c9dcfe5fe80a5aec826b307e0a0f9184b41f6161f814764fdc71ad4e04c1f216639684936858b6d40c54087e63fd070a80e4331c542d02f1d5a008f4220fe60382a072db5492bf743c074eb74fea61e855da873c89a6ff0783fd8a9cc124db50be40a8242c5a4d078ffc1d8140f9019dc5a1608406327727e8ee1135bcab41f884444e0889cf411010726a1877248ee5e2add7f3554c6a80adcb8322f01c0a1a07854dfa09c5e0e0129cf8027747be8861f843492282c34fa0edd250545f201c462d152983cfa10f720edd25b51d0822f0b0bec090884277178447c1d3f075cc1f20744d088482d24b40127f56aa9dd007c8581f677cab4543a4d9759)
(br 162
(k 7 14 0x1ac8a2123c4fb0b3b82a0af9a38213b86ad4146b290be6b0b048b21b8082904595b078a415638342202904ee536a0605415c7010549c52008620f028b8a53fa10fb05170454ed4b447148371681da91831011d)
(br 170
(k 8 17 0x297c67011764d431683fc1e9d434c22d172670114ad4141c3d064220db516b640c610281a5f16da9081a2117804f22303421610842e0a0e599680c6c1104454bba92681e91fa2da3569fc26d929dd87a9a0ff1524d1e61307178c454dcce5b3fdc848e5050882201190640c5f17d4c22b90dfe7f5c8f1598eeecfe162a0ad48069a120dfad9071180cf4d9049a56e7c190bacc0a0f054525b2fd8120f8a8984e5a149e44d1e87a2a5f430151edd8588c2e4d1396a7f4e40f1d91415229dc520a0a85cd61f3b84405290a42253b5031246202e636a06532d73)
(br 177
(k 8 16 0x642c1105c7a7116844c4da1697804089a46c5e3f2715064151e8182a6a0a8f4040108ab4010c97e49fe00be9b2b96d938018bcbe0f156d8f42ebc138241704818a8d90bdb1ff23b97d722adb01024f47f20e088022e091f97c4e16a2e13ba05c2c12dd0359064122bc86533d0483ad80933e57235009f4afe50707a15073f9645f2064ee2bfc4861e03f5041c1905b51d0b9009e47a0e110b1c87a730c912b27f0907a0eb62e41c223d39da83d3c8089c22094fe812b53b8770b191d87)
(br 198
(k 7 14 0x1906452310e8585a0503fc0b171192eaf4fe8085c85d0c5a162944816651b0220fe9dc2c4217b50302e290a818275307f9724d0449b9ead5781e190ea98820323bf0f55e1d0cc38481493fb4637e8089f6c1913fa020c8c47a1d7703fc8dfa862a2e0846444d44d0e9dcb92f84d1925c5d3fa02058040244e1697b5031dd7e975b290c42ecf4b9860baf0544e5a2202e9a122ddd59)
(k 9 20 0xbe2936c53460c874e6425b054446d864537611042db070c8996c2e12173060513ec7f23c812293e8e42fd1ed1cb8277e0f41c3e83fd7273a30885cf30e11ad89a07c90ea63100ff0b94c0f2e0bc9f9413e9943f0e161284c8457898145a31152d8be41d43f94b85884362adb1dc188ab3db60fe9b8289a095789c422e2087c5c86c1d7e6e5a062c23705139054e4607fd618481fa532fdd82a871cbb9346453619ccdb0a9cc452de185fb79050782a872f96c7209398f9d8b627048822a53e6020ec8e2d61069c46101cd71e20c34261eb0ba81a1304d841417fae42e3d2d0b0347951ae5846c7708bcc5f3b8bc5c5f0e909c96c3b8397c73b60549a77170eb980c8823a0f18858382f1d808654c7681feb907155f849a8b6b91380b5f2bc32791b808f41c0da9c043568c041424725184c0d3d3c812bf024421b01b9150a700858a89c125b4d0a3e51a80803fc157e190b157705412049bfc725b10d0f721cbc888371186c0ab63d5d8242a52016be3d044241c9a0f55631a7209dc1a3b8288c0485884dc17138d8b4541682454b62733b982fc942c462d172869705152d85b370289dcca6d40c011482135048a4440753fa0203f4d5dc2903f43d0489cb5342697c046a2901210b0808a45f2002350b1514e021229f3026d45c04dd93404b58b96c462d84653e78603213168a85a2415048896c376e8c40a5209c12168b9dc5420ad89c0a7729b50359))))))))))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000010001000000408005000000000000000000000000001, 0x54140000011d5048000000000000000000000000000) :=
(br 154
(k 8 14 0x5981e07a5c9456b310cb276429d0df62b5b0ecb60683fe0f03facea21b0d4a360ffa734102ad8b6139ea6274121e0d8074161079bcec071dc821041f20e97529098a364ab301cfc5437d8021ff4e93ac5158487e3b5b06e2101134bc21178ed6d3af20381b2c271c8843707f433020087fe3d2b04babe91a2494c8636090ecd15310412217d07fde50fa48396956b30047215431bc5a2fe40e864e3790206235b0bc1dcf0a8c27d24839f9646f2d8b4fb3a07aa61f0717a754a2d94d3a7d2b0993)
(br 96
(k 8 14 0x3874ffb137764c0fda256ab13a8008ea2c0f263ff0ff81d1ebff5fc3fe2a149fe21ba2c166bb54ca1205104dea6356c4cb660e9bc0f97a2c3bab26224bc023d4911e23a08143df3616288908914343929a08980a0dc15864c1c54372290c811021a1d01089093f2c0385d952e0d9122aa604c1c0781dd30d0fb1bfc0107478a54ec4a3c64538b3fe89e3d098bf6109ad346bf5055020e81d2e57cea984d483b6646824811ffd1e8dcf278748f0f4d67ff0c83a486fd47b64cb4390dae9d6e8c9620937390f037cd280844111901981110b135022f07874021222bd4e60f17042020b20444068dd9fe333a62acc2fe89cde5e0042c12d71d1141e2f2e047c8580ad47503ba4488413fe4e6f940a940540a7f43417d83c0f07dc38050e9be5b209e535c1ab95281a16b51f0759)
(br 184
(k 8 19 0x27f8ec543a044ee026140876c411408754c3abe8941529a4cb8b324802761db1689f4ac158a8fa1d1d9bda2a7ae09a022f5984477622b59054923fd04a128af54028ec0502b241b15b01115b2a48222bb13e87477178740411a4843491792e73627d0eb3897250975456495b1b01e3f2d9f54e7411b64443a3924a78ab1c87839193b8bc56b61aa02322b1b204ecfa4fdd0423f3a80a9c2db787d4e3f028ce178082a72118e8da7464068a83ff109f47e5b0e808b70200c1ff4588a79d85ef50ad3a93b2118466f1d9082fb09854fc3b615993)
(br 80
(k 9 17 0xd55acc7e09c425b6f3e8a767978740e030d1b02c7e678681d7fc8f43f64080667150ea687cdc1d0b81cc615854de020ac2a6f010b8561507ad1166f1cbb80c349715a9c811c8741c3084c7e16a70100456ea6e0a3381a0b2f0880285868386ff4e8740e8296c84110e9193a4e0387f47a57b20f82f45f59f403158bc6c35ea458e446cf08ca67d0aa2cac5e056741ff0899e9a02538ff60fd93d86110f82c7e0e6e122043aa607fcb66107d8050d0cf1f3ba09bfd4ac0705c5e1a2a02b3d62eb13ecfa61453b07c7d2d9593c4f3d0e85b0847a0107ad0ac3a3dd913cb676f20184c0a2a33fd162793fe8fb0a8ce2fd8df95b048469eda136f16c7f2796c2a76004f24fb0a834891080c2a0e6f1316c1d8716cf32e070ee260adbaa5a834fa069f5e42b664a03e45627415b407fc8b2e7f4ed982b4fcf1d80beacb8ac0a028e82d86c3ff9709ea9c9aa0e1a7d1f8ea029d47fe05f20ec31789e213e82c4cfe56c3ba098a7171b4921337acc14340fd94e2e6f1d8822103f60d370500e37cafe4da17dbab08cf308353e37e844de560ec1687d503f6a70bed0ec20d2d8fc1cad04866040383201ad0d19e2301e50653b0e099247ce50fae4dece3a0fb03a1f838f94e3b1f87ed020dc143f071dc5c34098588c762cc2d1584cf02c761d22b0a6ee8da13038163708fbed4383edba320c216a707d84217e816a522cbfdbfe35052b5bbb31a0583a5fb679bcb63f0be40d52acc3e5b27ff548127fcde3f3d2bcafb19d07e4924ff03f61f2699d1a071841285868deaf5c81a82022a5591fe131283ec4d01c7e16273d0359)
(br 200
(k 7 17 0xea533d3a072b0ac1e2be41e2b6d24cb94e3b00f8a6d58cbabc04a7c640fae1388482130ed4c21af0161ff97104754ffa5d3c4f1ff8d64b81ddd1e0b328b8ffd27bfb5c4f9d0f0b72e02416265bd73cdb247c8ddfc379d1cc3a773a85c0e9e56fa59)
(br 176
(k 8 18 0x294320bcde7e2b1b83d02139d8a91ac34092e4f523d10fb210581be54a1ff0b0041ff212d83a2c1d89c32a7209ac54fa5e07e752f328148d0485c1c540703c54fa1781c24ac6503809cc8f17f61095e78121505398e83a0720432422719f207e8021ff092dcba7f4340081c1d03c09021715eca183a2b0081c096a8056e5c1d3299c2e97d70046507dabc07e88c76746d1dc8a1700a94771d0f0670e859bd4e3f008c81c0b4ea976405b68847e766187424543d0b8043afa1ffe500e8a7f04c1be42c1c3a0e81c24070e82e12fa1e07cc39020554aca7d40b0c2b6bb382a814b97874642b03c6e2b196b35cce1d094d)
(br 144
(br 194
(k 7 15 0xf113e48fd03437ab620ea3207ca24121b0d279ad244f7889fe0d2481a1dc1447aada036c42c9408a487fa250168f908a181fb0ff43e0742d4a450d5900a8a23248922fb0ff5b4fc75118fd1e2f02c5f61fe98b622c8bc361d0d12586cc057660a2f1fb080a3f4f0acee491f904158d8ff603ca0daee2b45828742f410d1241a4f1f3b0944f1596419d7496f)
(k 9 20 0x1866fe835e36210cc60a7513fc4210d93c3494de03426f1318280f93693c946d3fb7a486feb0cb28927a4acc1f2f459d85e0f1080113864da8bf3318283e0d750b02c9e02a2cca0f0242ea71188f7eb80dc48085601a9338ea0516472061f178a94d00fded08aa47c39e52100637c78063e86361788c1e0e8bc2d3a5feeb8c8b21b27841d173acc9e6d0d9284f2b4e9643a1f5a20814030f379120b0142e1a05d9f59024093c2cdeb3750163ff1b02c10ac9fc147f9034de9fd0bed494390e83c5e2308c5edfae126880a1603e401c493ec5664a0b8bc02da3d23c2507c48f44fcb9a4b58722f1184f40d58dc2b008683ae60a0093c7c0d2789e0af10e8781e256f3baf07c1f8f9be41fd1242629e243d3f0154eea651ae1283ca24d6b080a1d0f8af79308586c7e05ebc68d11a8fc3e160051a32ad7706d040843fe1e411f88818250f368146a0d42cf35a9283e76122380b1227c908760f13e44a6d1b02c3621229f81e3b0845e095fd8f41fd270d07184266d0d93c4f2b13c07579249ff32b9cce2fec7a03270453c2b6f430649ead06c1c3fe11eb8ca4f458bc49af7f2501c029d50a4113d504c129a5886c342b4f09e67fd8b68586713a1827430ff82c3e3088f9368da1af1252bef00f626f308ac6f01c4a050f83524050b430ac1f0ea4bf9d8162294e3b4905a198de27e5f9))
(k 7 15 0x4f109dcca3de709d882c1c09d882c3705d781603a19fc47c9dc166f9976b1bd8a3f0e82cec0e8fd1417b20e88426a94393c7a0f5520e11af0ec7aa90e8430708d7a7fd3a970cad9358386f9971b4ec3a161e016d6266c9ac5c37cb643e4f752b))))))))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000010000400000408005000000000000000000000000001, 0x14110000011d5048000000000000000000000000000) :=
(br 170
(k 7 14 0xa875118ab6cfa42186a60e01c143e019f9bc54ca120288cfa00e39bb0d212d01ca673270445e790152108a7d72271ebcaec120e08c24420701c37249086d27765a9f900a0e3d07c8114814c55601030c5ccd1395b)
(br 147
(k 7 14 0xbb4f8c42a00854427d5ddc8ac8128c140fb2c837dda80e2207e8a92aa52683ea7113385a1b019304414e78fc1eb27d310305ade310cebe1bfeb40c8c0398ad867c9c42a0601007874a00a687fc188040c573a0899c3a4a8740e0115dd80fe95b2b761ff0be222f15ce801035b53)
(k 9 19 0xee2c0cea3b9041401469182f2305fe7346c18c54c3b37803153987f47a37a0c98021514b96321bd4a013702a1f1600a04ec0c077511a7501d8819b10650f2d8c0d019bc7f9e4680415a960f94065cd69187e1515e674688f2c4e69193d4ea0600a347e03ffafb134e58bd8c1f605e116f0281c0603868a8de3f08346d58bf5e58ce6a64691a469bc5502220706811070e94d1a025a4207414ea032988d1915054b41c872028d230640eea1d5661f0e43edb37a1808551a0a0e4051a5a095e429468e6c45a06ce168562936c575a1fb0b4043e118b6349a33c1c0a2d0d0de2a931bc94462d1dc340c9c1904327e8dfbb65a25bb1b00e5f189cc526303084afb23a0436ea269c9b6671c8eff299cc84b41eb18e4be10c681fa208fe7c3d1cba81c83a04843606f21c94c39208ace649779a4a6864fc9b2b923a34a74776fa2980183630a80206019bc8c5a538022907e4012f8a47b567737055965306e3ead0a97c0c9365b1828022f37b654eb32f919fce83f907383030fb3c5662019f5960fb00e0318b19cd4c41bd4341da39dc05260da4cfc07082d500ed9a41107ece62900d59b8db071cb3cec3fd9dc7e8531030fc0331658c68d18ac54d2646f201833c46a5013b93fc1cdef2118bf6b167accc262cb590c32c97cdc0c8ea50e8ae740153acc8d1580d4a6215a072d5a01d0d1a73530ace26f9d055b)))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000010004000000408005000000000000000000000000001, 0x14114000011d5048000000000000000000000000000) :=
(br 170
(k 6 13 0x62652d5687fd8f46502c32785ccb13f40926b2c64b46c91f2624fad9d07a0117e4c5fc31791941fe4f262c3178f6047f5d8bc2e12a553)
(k 9 20 0x20d261082e0f31865bc090c9a82e29035903a427d0780f398489c0c6b3a1b0e50667cea7803cf51842b91e8254e1d071f406490581ff4687968fb2667894416783c23b32687c730a4f41e4d788196ac8050f49bc44f7d0485ab21f5e259011907265ef2782e657d0303fe5952b1ce85e0f006177dcf0e9c4810e8524f0ecea34c65affba27926020f0e84a00bbe4354682e2913bab1952016189e0300bbe4e40b019e8634f0c69e8746808811aa7d48f67c63235df2468df6ed13f7c48f96eac83fc2507802d21a93c35008964de27d07b18d2279e8041f3e03fc4fd78ac9d8b98d0ffd46396b13d02339940c4f058389eb3039f42318ce6a36f3e81c948d4e9026fb1bfc256f3f91a0eb3275af26198c6a55a040cfa1fec9a0f03e73c0298c327d4089d68ea2d29ce66e8d03e533e2ac7a8d40b544c5aa50329472c63f9028d5905226011681bbec0fc4c0de409829ac4a7d07a1c2cae47c1e873ebbec1c2c40819fd4a9d0e804b3409480a2d8d09a06012b634fc9c5d9c8d8323bec0e161102d3a08ae53a271f409ce0f870306502079f33dce57fd2807bb5294a4fd4e9a8498806c30e88c76c09a402390e908469fe40fd61874849e5b96077947f4f9cacb0e9a67469731ec08454a0d6ed1d3fe42fca123941fb091e838630139b5c9d0e87fc634fa743f6004e7caadd1394ede40164c5e3b0cc084481448843fe46d281c0f18a758c81018e62e6f11e3a730080c626fbb09870844e111e804c61d4d53))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000014000000000408005000000000000000000000000001, 0x14154000011d5048000000000000000000000000000) :=
(br 178
(k 6 12 0xad6a0d0701c3e8780e164fd49968322d0b40e6901df44f7407c9b416693100a030946a981ad02030880ed8e4531c83cf427088e67c1de4003b6270537816830f537f)
(br 176
(k 8 16 0x2b4bfb63d02ebead0900a17f8f46403110bc02111a908110380573166c8449a6f132f848121908b381f89828bc2f829359c06e62a1a8228b6c8d4246703fd3eb91ad1d281217328222b6d8057c6fb36d2e2b4d0440b0120baf190898a2c19408446f094d03632090597cbc555afe0b8ac0085c7f207e82cbe0a0c414be12009bcb48b0c46ff61f2ab4be06659d0bc7f1a80ab40e0f41c9c07112e431359b60e4e81d3fa1a0c8046a07e5810045ee50189fd729020a039d03848ce093981fe67ca681118868059605c34de0bc621a12db16a0dfc0f4a1e10eec010f22c5ed93397c0d1117c12ef17c1ce26a73153b)
(br 101
(k 7 14 0x2a016584d5a31055bc528c8621fec2e4f019d054e414188f4b68d110a864d223ceaf8278a8f674d21104476055fb500c5b04af93c035a805260e0251a15279ff556451c97c27f51c391b3380829a94a0291e745a4e0a93a8d0aaf8b55a0099c6a394f85)
(br 96
(k 8 15 0x224421fc95f20fd9bc11108110d093784202738b0af903f4521607c0fd2be42c642e620c424423606cd6325e07e34c26f02b38178a83fdb60acf9940b0d9c8270d057944535a68b818a2c64541b849ad34b96d8081d28178b33a783e1086c34d70bfd72c2328211f278282a1f09fa0ff0ca1b7404110d6edbb5213c7d3b1f4089cf41c1c84b6cdb048e404109ac3cfa65188b8ca0f8dc011cd19941e1240ed81826394f9d)
(br 196
(k 6 12 0x43004121701a067401652170781ce93c72a342fb65f071b60e07814b693338193bc81e2513a69170181e4c1f600c562d83ec4c49e7ddd)
(br 91
(k 8 15 0x310810b31458983f2b105dcc10c2c642e6a32ce6861704b3816cb32c4d620fe9c82101024bb6d9c8420f97c555fe274a36cb652a50a824932db6cc36d84808b6de20d26310d170c4ca23e5961501ffca1a1f2f81ce8db219ce2c156700472296d9ccce069e10c4e8d316e9e427c6ffbb6b84807f8843494be17c0607fae42472770b9a8be79671ff71a2a0a82a31f301fc86ed8e42a1fd0546a0d42cea9fd40f5807f41feb9bb092ef74ca0df28d1c8ce8d2fbc859d41257ae4720fe8ac98080daec2ce41227a907)
(k 9 20 0x1f86a184cc21c50c84362a07c6a2a81158485f0f8a8244f3e0a9ac4a932942a81278843cde054f28318824090a93e043cb66faf0422a054bd06931de2c72de9d05e6b37a49a46f0bed1f623ecd2f21e22cb73a6931432748a6f0bfa79138c4de8762651706d466b031372241b1622129aca443ed861b43010b01f61f3586cde120150b049b9dcb605aecdeaff3589d281e830555fe932d8792d8899c93db055cd96863cd8a786b3f4283562773ad06092242ed61e5b378620c824a4197730c04ca6f3a0615807f90cd6d913ad4bfa0882e043cdb51b28fc1e9be46e07f8ac170107c4a129f9c8253f23cf8071a6d93c722723473b2431d87c191a0c87ce510a3e40c3a8f8063b8307c5fd09108685f0d3385f2085da01192f8bece8f93f08ebe03358ee472101a030f1b049a81c4523d1f0b109ac76d9192f87e0fe97c8a03351e59c21a8c26165f69b5150722b83146163b218aeec2287a451f034060c4a2b790764502d0c261a2b263cc3c7e3cc0840a4ce4fab90a9f8247fe0f88f917e04fc153cda83927e87f212271323c133e9f80d6c0d60d6113ec8f93f0be236a166d9383ff0c9f5623900cfad958bcad8261e86621dd5e65395c83231bbdd07)))))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000010000000400408005000000000000000000000000001, 0x54154000011d5048000000000000000000000000000) :=
(br 171
(k 8 17 0x10202be2123bc89f451149b568511c845c458f8391f010ba9c5234b38185c8399c0417db2f20e030a82ace01c58882fbc809a8411e839cba827ea291cd20f0f41fa0ecbe023d75084765f1703c02171481e788202a023d410eb483bb60e97ce4479d14ad22b3503627d928569c934e8540c8c01d0203db33808470a809a80d64c0552f2153929c0fd072810115730504fd49a762c7207874be390544fd97d56782947c81f693072d0ece2671485f736d8ac142c43fe153b0e6fcbe4608c73b669398e83a459fc521d4ec9924b4030ac8c2b6743cb)
(k 9 19 0xd91c879c4b63f0047a711cac46913fc3e3f3bcf0d414ea088d402711c6746973170e5626181f6ccf0bce8fc8cc308c1e0ffceda49d3d12eaf14e1b99d41d96f3c0faf4d1350c0c17e9a42661088226fe91a17bb3b86c0c466f1b23b110073a1211ae406348d809ce2c73119c822398d4222ece1d150053e676d9fc86394e82155ce99c9f60a85fb8b29c9f60d1c73c5c458044fbc338802433936c12c3348f41f6150301fe2b0022284b4e1bb60af6cf4a71a9cbc8380e394b85fa03ab43fe1502353ed838e42a260bf94484c047a0e1500af285fa020fd82a2415b36d01c750c1b9147e26e31da5f3cfec326158d4729d3481cdb05f90f62d89b6d254ac43a691303c6b411b45fa770fcec0c8d0be8a3f45b98b8763783c5c6ff12e0ffed838760c174e9582b3480c7e0e1b0b8ecdf262c4e5d5e5f47d4985c463887472c334898269c45e744e80b4d7ab40e670ef869d338265884d0ef2671756b9ee9b69f0a839008a4bf2fa691a73dbc3389a4db6703054930315a1e58c3011e8a4111482229391bfd346190f3dccdd49842db0ec5293c38b170046a9d230042a731cb3d9c3a098a41e1d1d8d5ba00423b63543072d))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000010040000000408005000000000000000000000000001, 0x54154004011d5048000000000000000000000000000) :=
(br 96
(k 8 16 0x226300b120ba040a390e9080a7c6a6f1acbe23e4021beca4720a1bfc724dd7030593e884042416028a8bc011d0046fd9307d81ff03ec42810022f1f7d07803960c4245217c04520a813e83c5c291c8721f907f4448085219730507b5c0c10b3c04e6c7ba04885960541a4d0b062224d35c64240c17089a842dee2034161531229bc1976ae4179f10e620b398183f749c03f45e8703a150de30100502e611062022f08834ca160085f7218994060d0a85b6c9c107bcfa02089c42e19031a82ab53eb782e051a81ff010f0953)
(k 9 20 0x8e6b3b89cbea5408d6813b80fd0b0496ca40b33c47ca0472266e6182ddc86159ff6431506256af0fc161b261496c57960761cbea602298dc423bdab78420903cbe479f0818942d390253a16ac4fb6b0fd0e0d32af884558e69cca31470843922556bedb40868280802162020918d38ac2c815589d4e090f29d1df4d9358acbe00a04ee6b050042a3147529a8b819150242e814397c44114580405a8c4d64de0490215013102a5f2d80845e6bc110162a8101204f4b6cb01ad981310222ad90dc32118173004d64e388226208c584a980931078be4080fd1923e414820f194dc0774088797d0220eac622697c4c1f90be816ad59941ea6163593882b6d20883211735c80cb9858a8e5dc316582ed2399a431359bd62150117f607ebbd7d28710fc81e588587eac6b27025bcb120ad8b2cf7719e3931068242a0055e4331398542d6a2acc56c14a40c11202150ba73b8020d5f1080ad39dc64a729e043cbe41148191c811587ff05fa2fe8ad04471bf419810e908a6238e8ac2aee02009a85f0110855bc1654e07e8c8091f2710302db6413796c0d38819482b18293f01442891f97d4e5fd0f401088a8623f07ed5a520617d967eb16f0fd265b188bc9c6f7a9ac06831c856150188901a1d16eb0131050f44fb37a3822291583f3fdb3c3a3901189b84804c7a9d4c061597d1e0a008442e6f473523))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000010000010000408005000000000000000000000000001, 0x54554004011d5048001000000000000000000000000) :=
(br 146
(k 8 17 0x1b74602369b68d2b00161133701fe0530a288211504035f02f89284f9e05e0fff10f09e8caf3f0dc3f936abcdb089583f9695b0bcb637f9b68d2bd9830561a209945b03ed5fca1f2f88d0d2b03682cf1044ebe4189414049fe02883099bbac0401225047e8a2361930722267046340fd0d20115b5d2e110d46b967c6c9c9ad484ff2bfc032103c0f209841a030b892f82083fc2c140d07b44fc3684c2d6c178e42cb7b20d40287138442cb62f89ddf66213fe0b0beb11289a8f559e4ff1f86d04f55621623610146a03008f20d07ec1fe0149fe3e00a357c1f631935918526efbb)
(k 9 18 0xa8e402dd658cb49b2aac736e83e4091b678be720a41acc37fc991402a0c3cde03f4248a262f9ade43924cd50200af83ec93054d42c3fc9ee8b82a172f9046a46088045d9659e6e0505b986f132509420a140a162313150b2b61bc5424232db4b74670fe46b590b830042c8ab74ce790b0d80fb0917e161b29b1030733f8c8612c8a47e83033f8061935130b075af82e79b6feb60a40c6a126214831231485efc00efc029040c6a26162a1582d8de5b76fc6f97f3c80147829142e1891afb183246d483252188e5961bfc720a114bc8e13baa9c09469ccaf394fe8b868093480a4e2e0bc7f26d678c8d2cb1cc16691380a34c57c2103242410d062bf6ead91a010b10afb186e1b07ec1b82c44062e627595b058084ed2be06618dfe970b209108994e6b312be0c099717663ba10c98b8be6b084021935a9c172e06e262acf6eb2efcd2069a0c48e1a008d414132db3caf2f80a3439aca5ca40c0c4044e8d2b3a844bf0d8451a06c63eaff1bc2b930646f45848df6270597c54620044e07f9ccff2b91bc26fc03fd3e032f8c8d4ca110be4e338bc126a560589cbe0249ac4278d02f6c1382cdf65f5cb6d8c0d09317f29c1217e865538a85fa0088f6de40c8b9959e67d706422650d4ac02fe054ca090d06416cf5f1fcd18568b0c493068c4ac2bd77f5b0bd9646845b60901fe63bf064132e194553edb37d869b60085d9c232f18af86303fc64f3ca1ff1fc0ff40a5c5b18c237e7939a5c6f09468b82e8d4f9cd7e069a398bdb6110056c378dfe67a32b18c3d2e03212468076cac095380d266220c142e37f80693316301fa6f0f7f8753))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000010000000000408005000000000000000000000000001, 0x54554104011d5048011400000000000000000000000) :=
(br 178
(k 8 18 0x1346a8c065180d0cfa114051a0d02e9c065388c8a051da0b090235ab47a56d380a6b9707f76c23e4046b2fa358663db3901fa03159b605fa02c601fa8d636d96456b6215f110c68d2c808745601a4c0146889be55ace0e81fea90be07fa045f05630111cb2b99f0f40c9de4110b907f9ac044e35db06fd25c228115af8081fa350046a86c60acd42212a604a34226d8980287de0e47aa7470d8111c95a2fbfe67d0c9f9ef08bc50b13802360652602693939d8b3e1eb193fc1caf8140b02ad42526270191585fabe0520c347a1b0b06c9d2686c2044021693678164e08ad4244185a4d9e1842c9cef30a4c25df605bcac9888f915984211dc982f808f476031c9ac9de409bbdd07)
(br 98
(k 8 15 0x941a3503f953010340261598308c4326359140263dac36370d03404462a054ea9303f42dbc8fd26b111854ea020a9d5260691c3fcb39c8be7e4182b62930ec79a83a088b113b82aab350fc1a89ff06f13ebc8adbb9e3e03f4228741b2604a99a80e47fe5b0b056f2bb5304c18ce1b06c980902753b91437166ac37399648a3bfc8ebe1150ecd8404038ca04e62c9c87e8317e912753984837f8df6ee5307f4ea4e1a2a0a045e649db3749359671394c028687aeb069ca47c88407eb3edbc94c36021cbb66d9bfe351499ce4b93b93bcb74db536903)
(br 176
(k 9 19 0xdb0d226831096c7f20d43667db5c8970bafb658c9c630bb64441c1113eb11934884ff20c8453e01b5dcc5fe019e9b201b58ff2015628f0b119345fe3d270164f7201a6a010883802ce1d0909d261734884168d06117178440e160d17d3e8d11938275c4c54054359669110153537d845b6020640217e5df3e030465c1fd1501fb03ec2ebe19630c45635db2707fb0fe45e67007724201938ab985f27398047401138be276900432cb1a80c560402cff25386c422e03fc32063d154d4300ff01089b611138f67c8d1a8c4026963004c62f81ff3e860909cd20887f418c02263d0b00446118bfcfc126a1384e0707f8ee23638d659ea0041a2ff1e859874e0081cc4271bfc22350903150ff846834478586cfc5d262f9180273088dfe07f46f91387fc0c56fc2f10c277e30cb91a07f5a3b63536c441c0376c9a19010882ae6425f934e6355180ff80207e9bf5da6a110709bb27c01091f86fb2688c4411002161b4d04874d42f8288c1103277f)
(br 164
(k 8 18 0x170f8328d44804ca06a326b8fa7196d46baf8c41c80546935f61130353e2057c1a1f014107049868385c651a732b05c0c8be1f06c4d3ad479498e51e1f410702f15193995b18930e4023e23a08385c8402712f21f56b6432430e4b3ba31075b118c530912d9128723700af86ad42c4617c0504234ea0e2fa2c4cda0d01d0a0dd5034015f6103f2134d0b118a818cf190a85cea230642275119a8070b2d82a5b39030359e0673c7c820188c54046c2b03839074f8047c10af9ac8a5b414681a5f35a14b6062327)
(br 146
(br 200
(k 5 9 0xf4b90df66c9e86c733e032709cb62d9885395848864d640053e125677bb)
(br 80
(k 8 16 0x349fe7d0b0343eb7b6208dc636d858844fb1ec8887a11f20ff2f84404217d39022390b17202062b0949ff1fbeb382e670183e3d01270895687e40f9590ffd4607e43ff0d03a3d0180ff0c80fe8ffde4b228d64f40b0680d04060c5b5181ab3aa2c90c05ed964121a564ff3e83ec229b8942c9b8488a4e1b31114162a02e1ab389c540fb0e8ce0d7580828370d1b00cfa01410023509179e4be46158d422db0135f06c183235150b0be027d07ec6acf4e02a751baf87a1a16274502f889b86c248a273161)
(br 204
(k 8 15 0x83fcbe11830b0020a253597c22057ca02112b53e5f00795df612622388c6e1b184ea07fc03130d90c1401a347cc205b502ff8306a8cc205a70b0d7030680a034613219f83fc9ca7c1f59102050d0ff8c2860187c4cdb395527211f243893acfaf80b030a42b3e5387d6424c46436d1a590ec1858f2090d88e41468da1a1617c2c55bfe524fc0651e2b558291e2b411b4fc2d4e15a2f28a81f85fe2a321d2c81fe09d49ac56035735e0cac83fe12620ee8b061b42c0b3f151dc121b311f35)
(k 9 21 0xe4220de71071423a09949c27620b364ca1384504ac07a4ff80859c446be9f46884578ac0472ad82d721bf452720ff2f8b22b116ced8eea9164e507f808be3a6a00d6c59468d43a2b072be1b8ac14042d9c630e97c720b216b10d3ecf80c1f17cf4049e0c03f424ee1f9dc1a23e41a1d3b87fd36dac59ac7297d56068da73a859ae46819dc1217c068d0b0d234fc14f3048440553c6a38d60184cf8be0f42f9552090108c0a3f025846c6b3c9728d5a879054786a9c2cd771a3c240caf8190b119086ced00849f80d15ae51a769e46d1e00d3858ee213cae51c8bca04d1e75468da06163f228f9a85f1e9d45e028f4ea3f010bc7a779f1907cbe41356311c22771047e0223f23d1f1186c4a0f814367e0601fd050b359048a3f1148f3e0284c7e0222c0216061b0d2707e410b35a9c8a23e40ff61847c82d4eb2af6110441250ff84404084acee3f1908c6b38a80950c0ff03468a806d7718ee07e86ac82a390101a2aad2ccf93e0d36452b211b5e3d592f9c8be2b11059e51f0b80ed8023647a01548e49fa3204472f3b6c61c9ac222c818158647cbe865901670131f834c22a5919026bf522b3503fe08802fbb60880c037d6723cd4351fc80200ed98c631c80df401ef044013e8c8be393577d872f2860698d5a798f4b90327f823de0bf3e468076c6a5fd0695a4f977d9e5656c46bba04151187cee72113cc1f1af5808d87e0b2198f1485818171191d7c031f3519c360200cdfe0fe956f307f44a5f2d8587e1b750d270355a1fc84c1ff2bd5a17cbcd7211590931))))
(k 8 15 0xa246e359f8bf0b1b8fa9c3636809212f83ec73d90d84e86084355a270ebb8d68d290161082c869307c958e42715bb94e31578246c0414058a43f10a68bee602164596143469a8aff1085e6889a1fd390e6042202b98586802770be0fe8c8b2426a10825cccf5e2e0d809978369ceeaf338ba342b0728602291c49c0ffb3a34158c450888520ab6ccbe06eccbe4e02460d61baf3185a9c810980fd39a189ddc0c69c0d8b1f29d348f06a083e0c905344109109b88c440290556106bdcc2c053b9ac9c36232904272022290ba2c95626b0b4d2f87f414a2c37d9c94eb231434bac40a23134e69704abc42653702c4eaf1b0135cee0d938122173ad03))))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000010011000000408004000000000000000000000000001, 0x14004000011d5049000000000000000000000000000) :=
(br 112
(k 7 14 0x2f1e8a85a6c08ace5c0b152d3e803e4da262c968febd8e01c942ca6ca31c5e2a5916894ca026250f8a8771d5fde0765d4dfc27026169b033372e02c4c364a08d4838f41788f8222cb9696cc704832390b251d0655211598703b2e5b2c85416762442e1625a1)
(br 96
(k 9 20 0x326b1d8ce1667d8c21082cff2911104d140df21292c11084ff83eee48a0ffbe6160e86ad13c28885221b278ec44c10b430650d27bd45e9102f91da193fcd24d1279fc760b56e0d78278e8240e234353bb304c12a873888a9540ea1f3490f42255b317617aa3040e45bb086fe094d079a483ec763f8ef050d522253af02a92cf1859efaa10c292d5678d8bee5c2480db309a89840a2a7d0c23bf307ca3760e0448a550442c1d85934bc54e4053e89c7661248e8174203f36120b50b2e384e9704158f3acc168613688a976dd4b839a2fe5a9059e074d92474d1a101c556fd82d523b50a7928249bfe19008dca6860950f1cfeca4f013f9a18ab752e4f3950922a96aa8474434b93d439e1e2682c4e0321149589086a03890225e161fc5e22559715134bb269fc7fb9011d5903c2fedcd8ea21e83c163eacc172e0a28fd1d859283812192d45e9f006e4a616451d50c383b1113cc727a68fe224a5901d0e0b5350ad802808e93c4f049950f36a1027495097994541c93ea42a068dc2a021e07aed4263910549e5b112a40897b3d521daf599d)
(k 9 23 0x1585fa4f11c4b15e381cfdce2603fd4f31d2cc7561d039b43cb9268221fc86450104846bc0e422283c064b1bfe3f472700a96031b6535446513287cab47a456aaf638c1069f87c466543790230ba7fd0c0e590f4d9d8ce97a103cca05ec492088547e560fc764b01955822ad1599971cb91d06b4d6d83fa3dab0e8bd3dfc5781e1757954ec543fd00221650a827eabec40f93b0727a180f368ea21064f50c1e1c9701e032ab3f9422b97f0c25fd328ca3ff1043e0cdaa1838a2071a848e42b155246b3fb08722f0f9da7862bf984579e1ff8ebe9ea31828641d2792c6308d8bf82f0c8ef92fcabcaa86158f34eb525955fc54238d9fc195794d0eec557d2ec77dbf85883e4fc940ac0e4368f8d8878861e805fc4487f8948e632583c5524014aa5c9795b543afe4f905429828fc7a2701b080e4281814aa920f83ca2298289f23b8e3eabd8e345aa0e7d2a9281283e087c38984e57b44542b4b8081e3a873740cf68e802bb490655efe8713590730e87be89442925dc4a0ee384c56844703a4f508793e56156b3294265158551403ed242a27c9156459009543aa112456a1154b9d06422010181ccf1fea84479f4ec92a12513e114df20763a74d7e64b012789e07112b244961317a3c270987cac2203595b0b)))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000014001000000408004000000000000000000000000001, 0x14104000011d5049000000000000000000000000000) :=
(br 178
(k 8 16 0x186392a4320e03b285c809be4320fb1cc22468ca98061f079954a03cca537d27e63c29cdaa84812afed1a730765ed53e4e5b2d07f0c8e800dd93f41cb6652d078130f1681cb6a60281d169945f6a9f1908a07d80d6d0858d693299fcb617d083a077a9f45e5b079fd435af223a4d72ad168bc72169e6844d398e439178b99425bc2f508740e111d85e1d448ec721e839681237f8e5bf4c3904c1cea0bf7a3428839fe4c47e8f53e8441cde0ea346f9d52140a556a8be44c5a8df256fa9f44cde656d250df32e0e9664ab604cfe750b4982f9269bc22654a928a61105cb95424652e5d465298283ba617a17b)
(br 112
(k 8 19 0x144863b0f85506acc2c2b49a0d452a89a741f91d9fe4cb31fd504db4a1098b40b59954a10089a557f2d016267e7a1689a765503f6a1068fe0fd9541a07f5738980b03968e37f3c90c1f93b02616ab661bfac7a7e360b45ff135081f63b1f9b47c54811fe3542568e80b59ba96c0a55308fdb41b01bc61f599542c7e2d15016931d85f2054edffa23e4ee0fb2aaef8c3fdaee8405a4d861de316a7e405a4e85b7565c15014046ff0b43e931e8e85ceb1e87ada1d16b39282d1e9f7b403d981ee09f50fbcda4aca0f816557fe83e0b0eb5d5b42f1204a1178247e4a1d13f21dd59795)
(br 118
(k 7 19 0x92e71266c36012a1433fb8c93cedd1a23e270eb47ee8b8d1ecff73926cc0da340e09dd52cd928b1250f03c16a65a2b364c1091ea7467e84ea91d0ffd1a9d124243d42038b42c56fa002eafaf202c754aa10931e9d5284b783b475f66c163fd3)
(br 100
(k 8 22 0x338647211848f400a817af5b442e363d2f00a129fd0e8686d23e465b2488fe5309c3108023d670ef28ce1103f47e210845c060b8947a3b70c726775094d0955403ec02b62ad0a05671f9b4162a11e6d028d83433d5898a96c36d292848b90108c08320b2db6684e5268e80f44c768b1b228a96c4a2a936943a73262483ad57f2d84c5e0996d43276201ea67912c081e750595437f85e552b0799d4c4a121d50be8096c8fea147fa464c185fe4cec7e075175a676c81b069f64c3a764ba6214ea0d2f11e8b154b83c4a7226a3c74bb07a4c4a425a499421d0f24c947f6be981305c98fed7d3d516ca80238601ab0e9092c5493b11596cfa2d9d)
(br 148
(k 8 13 0x19c0e1e4681fa098512a899bf46c3ff0020cd7bfb5c3c3917b5c7c2f068cf5e3903e0f0b2588f55ae36cb928a8232ac59b41a0f2582a07c84c1b5ac584e5b6d25284b62ab44069dd516c5507a7756ac7506984962d81b6858d946a0774a60e1bf53eaf184612680e2cda2a91434540edd4e9cc985e8b4980c49a2ce45e0bfb6051a424684fd2983c6c9c17488bd625300e2c24018d87caa0ca3d6a55971280366166b94c165b072d)
(k 9 18 0x976b846261ff86eab0792dfc8a26c96c2492fc9b24548d086125bf821510787d8336a112d421a763591c1e3f0381e6b269822b4725848fe47d9b48e07118d9a60f91f2c16708536840f0d8fc3e5503f1e550d699d9281a0ac021e3b15284006b474728a3b931772a151de983a013b9b41a390dfe0d5697bc46c1bee4d3a5327254765b1f02a24d0ecc5f913069f47d0fb8c3ff029d96c07b8c261f598aa483805c32041cd314454121fc08e534431f4bc28b4c36228d03c24e5421a4a8fba9860700f1b6ff87c9a2625508017f1284cb69550c982250a770c0e5b532851a07d301c0f4b8acb7268d69b38b6128ecb63e4d3903054fa0a9f44e95048ac031105602768489c09118bc302113128a94cfa01670574c11811e44d28cf828b0898ecd6251504634e45e07550b065a6db13844550f8ec4a3ccec2616154127a058936422a91288c3e00aa41437c848d9780fb3f84a15e504eedad0508c3c9a114ed423e3a03e8d1b4e89c1202078889d139343e09011dc305c25f1018246df2934455c8f8e9b2090e87c4aa12cc2a25052a97b39b20b33b4c61aa4aa362fcb09122295414b30d3b0f552550efb6043b3f8b80b69bfb9d131a07c9a02891d0df65507d9c902190048a11177da6fb3900fd27f5a6090d728e5151b1289c1408d98ec8a088161219042220b49bb1f076490bec4f99b551540fb0f072d))))))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000010001000000408014000000000000000000000000001, 0x54104000011d5049000000000000000000000000000) :=
(br 162
(k 6 11 0xbe61c5a6feb3c074261d4c284de1a02112a9267d1f956572c45288170742e1cb64f9154d953a3c2e5525c98b655641715)
(br 174
(k 9 17 0x1f8c340af1d9d795400434ea8aa72a9667add9544e4c1dfb4866fb568ce0e97ef38c4e1f0a8274d7287c7a0541fa811caa4b6bc1d03922011e83f2ea1fa58e40fc34961f95b9301f1f8f4bfb1cf183eb62278c56bdae97ef3b09f22d864cea912c983ec3ef16d823b2042fde1902a1d48b38642c3dbbaf7f0720914e02171a87ed4091ccf8393e0ff8644f8041c322db51d0b36a8989c1c94179db6a0089c733e0e758e80e332613e0fd5c9bfec3028e83fe1c8d43e5c9383aa7bc5123c8f917944a70694ea2350a72fe8d44c942c8f288d433260e3d1100aeb0154864de038dfa22008dfa0ffaa43911ef8d870138984a9ff5d808260123e59c220e9ef7b289a03d9b3c1c87b03c6091f93e43d2047a072aa292c8101d0336097192c98b3089360413de008b5725c934747c1295a07dc9bbc1c253ae4c5aef1d8795)
(br 158
(k 8 16 0x2cc7e22c3bc62d3e9bc7f2e30d3f0263038509e99e172ecb3181ecc0e97fd4217fdfd9633c6fdef974d32ca7ca5517d9daa10e81c039547a5a8740ab3d5e32cde27f250b29bc87e5082c1233c0fdf2e0ee58bec07fc1d4225791f06c16113376ad31d03bdf2f0e0b8740e0383ffd50ff94e3b204166c960bbf80e7f0b85e3737cd875f4008466cfe01dd43afa55cb08fd0166e043a0779c450d81497360e552501fd010b8f5a6670e8819bcfa193)
(br 184
(k 8 20 0x11a1d329bd27a68101cd33d3c9a61104c4a0e1944c4a2a558bc2a17d39bec340ff7a60112b298c0150baa680e25550ec0e2ff8feb9a62a8ec00898ecdea1650f8de93028fa5a49995422d17d9554f5cdfd04566550ffe0d3b01b2624dca67cc3ec1a153b09b19942a8e4ecca36498f8941c27f4ca601d8cdf3ae2a87c53a149bf97e43717e4aa2a8e4fa7625790ff80e1f07684f265431e25b2188647de08021d78ea854bf238c0a5b16e0854ec19c028b06c1c4cb4deca71b554c657faf234aa4994c1f07f0e347d12d58bc6fd9ac0ae5810ea3ec0ecaaa1e32d8764c5a25d509454114abc7263f0797)
(br 206
(k 8 16 0x651ebc41f0b306b085bcab4224322f00a2d941627ae2a608745a7d015261d368fc5a7d0ff81f72e778ce1d20704ec0eb60099c1d0099d344d0585449eabb81d77cbc82bdebba91d667add4874162d537f2043a072043ad303dd803e5944cde6d154301cfe01c2ac1d70740e37da19ffbc94e31e89a3d0ef7a34228244cfa8d9305ecf1d0880737d83f222815b6d42fd9b59e23f4f1445bbd50496607f6d48d1105b29291a093e8940f85c1d37e80e190b8267c0711c101c9401535b9787)
(br 34
(k 8 18 0xdfe0fef185ab49b1682611422559b789e46d849b65bb1280b1d9826b1ddda4c3fd83fa4ba6cf7f05983e1fd1ed4ad43b06b687fb07f5878c2c0466caa7f810048a2e30876340d9bc9645114dece1d010bd094237a3402a1175b103164a03514aa0f26369bc3ab301e85a29bc5f92a87fc8b0eacd9e93a119c3a2aacc542277c60ee4c0d535b093810e8541555e30756dfc4af226e4c161516895bf205acc24d660bcf068085c2b42369c66f0ffe4c5ab36101a554885cdb4267aacdab337b083e4552d8b44a2f917dcb8754503bc64107e66c0e898584b2dc985f2651386c9401cfe5b010486ff1d9305cb99e6f3688a6f03c98ec09378121d03c982e5d4c0e8ff60fecb99684770e4b4ea4f83fe5e07d387)
(k 9 20 0x5f95982c0051235ef6505eb90cb41c90d421f0b16ba8262d551d805653f82cde433f02caa06bc6260b7b70595363b21872169e87dfeec0742ff9b62c962a6f13250b5426f048461c6986fb2ff4b43e260b01ff86ff75b083fbc6f10bec2daead0ff81b2d0f8fc768626f8c130b7787eecc10082c941844c0f8edae03df820bd04fa064d4fa3ad30041219a910d76ef17c85eca02c961122aa437cb189cbfa07553aebb17cfa86c961c1c2d0da4ff92cea6f1521ff50b0f181f22d0b1f82a835878c5a3f0ec5a070bbe81ff9f43b42071fd9e082e2f0e81cde2d9b01db3128964512b6b3e840ab3b0c3a2d186039e1f04e3f36e0854fab32db08861f5481f3705e7855ffbc5f61d8744f9508aafa0701d1786acc07550f83e0df2028175479542e1103e0f185895e4251d8191fec763e275b075fc213f954da250901c0f92349476038943a08e0a7d6cdb7fef0742ccf0c87553430f2e71acc3a1d8750e1fbe96d1f6070745f93f87fe55611d6779e184fa6b84b011be61c4d2e430b839fd9f7604b2f67f1b096c2f0267c4b1a88814df0e0bc822e050e9d876ef3cd1e1117e4de3ebacefb4fe678415102b3c1cdf0e088dc7eee6cb5368443a81d14aa5b17c9bc9405378750e9f2aaec5db3c0b2ab5d9c3a021797a193004366523c0ea5fa9a55ed39a1865038080e1203a364c450c81c75430e0242e6537c3bf82f921dbc761b80d9d4ff65e220387e45b6f932846f169e85f20b4742e11039be1c87508758f3c45088dcb655378edb424d851f66d37a04aa23a4f3c0e87279753)))))))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000010001000000408004010000000000000000000000001, 0x54504000011d5059000000000000000000000000000) :=
(br 158
(k 8 18 0x1b0bc849fda0e9449e4624c5aa245871cc02795681f60fb02a693168273c79670365b1616a4ce427beb455a58924b47d93268e87805e787b565da640a343a009c9ae7f11e99161d1784472ce58874767f9604ca10e9372c5acfb11025e671c8464d1d098263b68a6daa9e5584c721fde40fb4f1b89e1d671b93074cf2d6b9fc24933188d0e42a3ce4fa0288caa8f1b1d4aa7d3b03b624f03e5ce7d3fd32505b7697439271a11ab49a6303ec740e884aa392d092043a16b20080c7202ce47412d365)
(br 118
(k 7 17 0xa8fa3b67908ac529349c01454fa260f065b2a63b214913f216186920f1289fa1115022d9491d8943a172105a183a03c543a134549c3fd0341e8d0e90a4ac4167d7f00d1e8841e922558968a500844575c167d124ac247d0037d2b098575f4c7da12861c5885407984b52484162b59)
(br 138
(k 7 14 0x271260beb249556aad010042a3e8b4bc178d96cdfe0f43b260e8ae18c87d935892837e81fa353997b0c021fd0021d2f3954a2a8a934659c249783d16d5679d8462d96837e92b6476050ee4a0b7fd50163217f64e1d0bfe7f7d08d1e365b256581d009388cc60a5e11f65b23c6c942a0b8b0023d2f87d3)
(br 96
(k 7 16 0x1542e4f13f4d5ea503ec3463cbc3a0121d4ba966e3c3ff1b25d6cbb0047472009a2bb2f1fce46cb63fabc0ad34f130655e132d92ea8532fe4b74a07c8973c0cac52e01c30b8124f67894b6972f1c8b601d3870974f9b491840bc983226256783c23548e9084949a959e54b18bec4ab60bcaa1d159759)
(k 9 20 0xcf0ea9e67abcf29a11fa9bcf058be944f97f03a17810ff9240b17c3809488ec0a3606b449e054b0562fb4593dd41d2440a751dcb86fca48862b13e4ec3fdb45847398516f34913fae944d75923a2978f1b08636db2603a43261e014aa0f90bec1e6b8f4b29727a48924507b69a24fc83fe6d2ca5cfc5a8fc2c9207c83cef8c540b438e50bd50bcda1b0e81d1beb0222582cbc3aa3cbc1a6727fa48a25292564511ab3804c3261d0924c7389eac3a6707a4984020a2a40874da27bac4f930a94811185c0b190ea2320a053c24bd861d30c3a0341692612f05152acab49b153130b22b6d0ff5ce9b6881ab157b44b1689593c067cd1736e7368db5e2b278d72cb689d28f30f264a19f548f1fb3cac5901814e6dfd5e5627e9669417a340fb56cb9661c1f81f61ff92cacb29326b600522cf0e837f8490d2e0ffdda989227c91a9167cb8755e1e2526c27b390c618be052f36a62525caa53790e9d855619be4459445ceacf4f18428a19becda154ea8fb17fc91d7679b4138c8f6a41ebf9da984874adf43d5280c752ab5d1a024d005b23b488462c5e729549a721d00401152682286d714ad597c32049a552f0e85e81390264ab2421cb640a1d5bcb11e364b058fd021d19c3d119584a440a0a83a8fcbcce2a7d46a047dad0fd8ab3d1183d1540875ff940a8e45e810eb2dfd229a65854151197e4da0a88f5d55842389ece1d2b0fb363f36a180bfea9670e95beeb9d8564f2a834fa0728b8f39a1b55ae4f0ec9929028d1c824393b87d3)))))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000010001000000408004001000000000000000000000001, 0x4454505000011d5059050000000000000000000000000) :=
(br 148
(k 9 20 0xcb299ac84164f3bc073fd88820d53064ed13b5a482d9403204064081c1e89b50882464273381c02039323502078f8b085226b94c2aa10382d95024f064d6250647e2cdc8d0099436093180e010c99cca953194fb70c0126802d74a81c9e09ed19d424f4a81c023e0683f609354ca364e5e0422a09d75082c8148804289ff2272120402ea0b19065b2279d5660bd593073644e03f0a228981f54ca164293e24bc2d7544a169b0786e936ca441e360dcd76a1b0944c59ff437d81c074a99d54018522c5502c8c985e9e61a54ce654d00e4fcb0a8aadf96301207d93db25e650df60e3e5f90071048baa165e651aca24f039aa650167022810b27c5865214925e8b1b2705e37f75cce4f328a84d489e54ec8270d808c84b212f096036199d162a12461b825973f93ec49226e5cfe4f018364c4f3a8342347834c366038341f2247cd2497039fc4f03accfe01248680e4c6c4693c352f9713f20845e4f9b97078904e1ff922151793f3ab2e070985807130592211490249e070586e4e2cbb6526cef05d780e4f1d55f2797ae7213e540e07c80f907a6e5c0243ffae955793c092fe49ec507a6e5d4c50c883ec1f4a82fb9750929e207d94d8ab50bec3fd0bcf)
(br 106
(k 8 15 0x1026d4220493cffa06d1ace094093c811108203933feea895c30ed3c4ae181e9e1213a341225e859c073c2723e47a488f5241eb3f5cdf913e4eccb236ec221ab2cdf61e89f22462d9e932e1a8575c64011e9ae12491380242005ea9bed841f6cb27e42a3ff930940fb950730c128f4121ff07a45d52347a2a5f907116150b048d50ffae42a0e029532c92154ba567ccf45a040b4a9e888426b04e0e8d279fd426781c07552acf526daec27cb9fea5aecb0122707279bf41ceeea454a4404e66fd6593d5fa0f895964f408889a3d04f9703b18589d96099f2f0ec074a876951900e171e0689c9f94902415890990e4fcc03ec4fd04cba5451278848a225e4b89eafd25c540f4486c1622498b25dae4304dae433f9bf73c154ab3c0ed73648f96439f39)
(br 76
(k 8 17 0x9ed6050c8130948914d63b3a857d81c4d8a651dbe816757393ed4f4136aa344203a55ba9ea100ff808741c9ed7091f0dd6a752091807489fdae65d106c1d1048c37a2120f874fe49269cd3e6c2ec1d8a7f211142fd20b9c4303a24ed2aa109fa0da08483e49528421c1bb21a7928230e45e9e010e90cec1107d9fc1d87fc9ea66a924490885fa9e7d00c3f2a6a9f684162fb9700ed76eb0807131dcaa841da441cfe42e703721076ba5495393a849ced5254266c3b3f8534f13b8e8407c9dfe750b13c32278389f420eac2164309c125413372f26469f5420300e1f1fec448a4222a3cfaa1273140fb29a3c9a12269428a934f0f)
(br 94
(k 7 15 0x114051a422a3e8d61921084926522a3c33e6d5070450222845b281a90ba34811ea3445114f2049e25a06a4063fe8dc58953393c021b41478e916b508807eb0ea34851e466c84432911153c911b9051e191b03a679127a69c89a49328648a0391e01671b2723c720563cb9548641d2ad7650220fb12594a610a5daf2b16d509)
(br 146
(k 9 17 0x1522301442121048ab5211e938cafa3558cca230411dea9943fe161e8159709a6c0b260a92848514988c5596864b93d98126b06bebc10766d040ba28dc1461dd90c0a2184f2c164a9e0a802910aa0842d745345aea6288a64f25804156a0e42a65252891504016d8e40e504046e126fd1b00413212799472c6075029141289e8a209278cb6704a08848f94209be40b4b1c8d937c9bf44102d6a1b27a89e8258ed1210a48293c0151ed144f64c210f44a2137d8ec9e01604325132d48bfb4f82ce4052881f63b1563072a28122c210537d938683fc888bf206f9111a8041fd549bf40b4746dd977ba02622b9cb0551a1378ddd781210e596a2a4f5c9146886a2c2d0c1ce58769d52454761204b2f64cb07ec64650582eb865f988cb81d077b6ecc623c8b363609865276a0b951f)
(br 153
(k 7 12 0x116c311f2454f2541a191766fd4ff9a2f9404a880d3401276235e3fb748f6085f21ffc981154b75fde2164d92cbea97613474125f9650cb9f08ca833864ecffba1557ea81b80552191d0dfb1bba209345e011565d723c1137c9ac321be4ce8f1b0249fd72c48742e0b43)
(k 9 20 0x84ffa1ff412270a6d11508a088a411ff4160adfb0df20587f43bd70082a01278c11550e59421f138a19307db2e7e5c166130ba1048083fa4fdd0764dc489e3fe8287fd519300a41151353d504e4a0942c4f1acb14c0c9383fa5304a9208a9eb90a84542101f0da491c441b4d44804540f84d121b49d76ea5425942f09e6fd1bff54a12989facb651da4f6bea99424c50f8229e2045e7a12008d8127d46a042a1b273fec582a1965526820941202cb0a803aa3e4f0891509594fa164501a0501410551a958f3fe8e81265082050f8ffa2549594ed1ff4c6931d0a8589c040121a54a61942cf43e271907cca238601f63fe89e092d4ffa1d9359ea8a61d2846b1bc5874ffa37d8a82219076441107c3a370c8d80e583fea183a4fd703e09d7dd1423e059722c1d65952507fd5085156cbea83f822a0f8cb7f5ca6808d597328480a5102c37aa9e10c0422893546c1d0a90c24d54f252f672243603f42e827698c4e4b052c53e151d0ec09971158a1cecc2602105272e4f3b0b2cc3ffbac0a1bc280bd42e360042235411042e0b124284c05cba889e0aa60aa451e4d11a3193f4a61675a08093c7754049082c1d0494d9611d70944f42108a801411a94d96044543a010ff9f4175eca588543193482eb0127ea92a090ab28470c3d0740a1f97354ca450a3aa65b307c1429a842a16268f46d04041085754ca1295082510f8d49a5e9ece016030a4bec15254266c9e3b410049e3e02435b222128dc1a4f07c9e954885a24162ea42f0f994654486c04350089d051e0549e953a86c3a2f41091824b598a8428b32d48f48b011123)))))))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000010001000000408004000000000000000000000000001, 0x54504000011d5059011000000000000000000000000) :=
(br 72
(k 8 22 0x314866fcacc3cb173c3fd34cf3672a7f0433b790ff5deaf8705d9450a073c3fd0387627c9b543ba931e4a1dd55971664f110ea4cf217fc3fda10ab66f11450a378b10be637390e966550795248ecda655892818276a9872aa5c3b56955821fff1598f13b35acd0c260e27ca35020ed9d0fb1be43a81a11dfea1598d6375887fe2627cca824a565daf02670729795249b53c957f0649f424a8e5941907fb2a01328eee802070041ffe181eacda1ad08764c3c9107aa2120f585ac4f244fed32fe8d31e84aa4027951110fe07611fc9f21d36b3ec44333ec43ff2cc3acf0759ea2773e0ff4c207a8a1566cf370f3ae04b4cf2fe6ca450d94925642a44aa488f53c41488ab0208a7e183bf10990c1c813385c0e1204f3c747890c1ca9a16553)
(br 152
(k 8 19 0xb32a9b5620303213828e8a7f506b9c825e22955ea8573c5898ec2a89a6c4b06c5e4b617f08a0a0311954a72a88d0cfe2286e2e84e3129fd42430aa4aa13f868fc674f3b9302a1ff2cc7e4a105664f083665f943b087c4c004ac4c93950061cca214364fed318950f4e4708a373b8848e262a0a9d90ebb158555e276b0511dc6c5438ec4d009c876152384cd7160851a362535a559cca06229ac2a1f92a8a6b1307fa3f2501baa0700c38eccaea256ac110393f2a15251daa91a289344d39938f4bc05539541389f60a2aa08fe43588192b3887278349474cb424980c1b01d08ecd5308ec06072b5b0b)
(br 184
(k 8 15 0x46371446e159540f4e0d118d8aa072fe4b28a01d14320c815546ca29189810cd9d8dc8a03d383b0f88c6e4382ea17b5c0e1fc65b22f19f277360c945b2261dac87411398753d2c4f022958dab04c13214d9229e0e0383d6411a7978fd42039343ea16506d0a6b07c088123f53639178a20e13210e7b2914f50922814ab6564076ca456e4c2fed148e6b2cc8c7638c3c76b34ffb441e8bc72ce0fe922921d4f0ed4a653f8449e028ed1ace3662acc92190089e1b24b38b34d92484114f8b0323b0ed2c1b266b9dd24bc7f6aa6c893b045ae774939970ca2f5990b441c034bf242973f1525)
(br 200
(k 7 15 0x4d27ad81d13679943c5581d36b109909b5aa26a34062f1083c9c0701c4d0367f9056c4f8b9022b368c86fd674a848722ca7e04810e92856d133b3d2e0fa523456fe07f427ccb83d3cd567954f528904424b592991a0f09f60ff8dc971640a34e43a4b2a6b8bf27f15564008749a55953fddb081e252d8aa2659a5c81bb27978361283f5c9eda1da109ec21356654cfa53f0b93)
(br 80
(br 158
(k 7 15 0x3c83a9144c420e253b6350238c1c7225408ebed07f6343602026edc64f29db3027a0fd9e05131293c741d67d08413a9544cfe35516027333b3c3a0984a7f0f01a9caa6f90503ff4b87fcfe760741685e4e3530b)
(br 148
(k 8 20 0xf89c3681d9fd626a14d9ce7295f627a902c9e15670ac1c940b2349dd4170545e021144a02a9391b08c6ea70785e963f0da3f299fdae2a07d95e5313508c1eb55878596c2b0aa1f75abc04a233b54166d15976b92a1c0e320640d4485cc2febb1513f40897b0c6ff7902b2507eb838272789fae671503a9ec8593693c04c2f049e6d79253080ca68228865b62f2c604a71c964595503b3f440b1b8350b27d98442a9cda4a9b30a286c289286c37ac0392a84c203aac361a03a5a084b5103b3d6e440b119024f8dcaca7208de44a711abc4fd2bc35ae2a4a028dc4f308a94c160593ca6150f02c1e530ac4ba80d551180c6c00c56ac151bfc17162f4b0ac32535b09)
(k 9 19 0x2b4b82b1ff86ab6761da4426fe038ac22c028a4b2b3f966cc3384a7c22aa4f034775515497aa22a3fc9fc61f8743e55278b3758af3dc659d880d6cec1f610a0527f98341fd2a80e7bc6cf36a98762106aac3cb51a96c3a069541f64a1aab72e2525c7619128e84a5b1da5de458ada98254081d1fa1e00584da024220e191307e41904ad8da1e2506475661c6d679142aea9aa6d0f12d021d1ff832915b00682b68093c965e840146e9c460f29d5e231308c1e38c052f55d388c6c3753924556101ba92e2b47acc5315d58260f59a6c0b8b5902c46af2f4b05e892b5983c95fc2fe6d5ce3f183aa070d912451facb082105f29349e1f4b034820f259d4aa072d41a4bd525084e31b00a5e1d2c81c3e960d89c2fd0d2cf066cec4926c02d8c7a416100c463d491b01d56eb4e1c81d5402a2416268a0399c9e4a1f8ea4b1fbf8ea55038aa4101c3497aa4a6112ca74d068820d608fcd9d97e421279c64d1093cbc3a539159c0b81621139bec3e4f2f12c743b0d9141b5507d6655258b97a115)))
(br 144
(br 84
(k 9 19 0x104168fd07c83f2c162b9c02ac8749e1e07b14b22ffbfb5c5f900f53a450cb23f0f49e0b2c8fdfdae2fcd58bd165623e4162b3fb9d62c5970463d73d68355e0b070441976d78462fc87c4e590dfd60b55fc236889ffb307acd7986259ac47aa13fe1bb373d78fe5eac1b0bfe590512dd4258f86c7e410991978f2338441f07b3fd643f8bfe4f27f95802d6414f366e778925372f162ca5d664b86d14051f92e82462c87b68228983ebc92594bebd288f496086c0f9589cc3e11834361fd509e170d81c3fe0dd387c06b06c4410689c3f2e2b3f07c1ff1d512ee30fea8fdfcaaf20347e4f751dc2e2b8f11879d81e4700c0a1f01088751f6883c235e588387ac12581fe878987e1c8fc7d6a0a0692dd406122fed222f1e83e03269d44b1d9f958ceb307271dea707c9251e0692c14084ac65de0636caa1)
(k 8 17 0x6c57b08fcee5c0e1d83ec1dac49e0d1ea292c4b030960eaa17f41aeb1e80d622aba89f2af0ec1dae3ff0ff87545a59668a22878ea3e1d9d4140626b58c6271e82fb13e435ca1d8f8eaab2ed75925c564b8ada2eb578ffc2b178dfeeb578aba21c93401037fe9bf413d86363f3ad58741b3a86879162f0e8f85e052a98637fa2c722f1b01aea032abb8749dfc0675c9ec61b048421b0f01ff7f5285f9529fcda56aa2383c4b0d9581856550ac4f930f587fd0bed620f19096a2471546c4d270f8fc1e12ea55b8de22c9f9544ff06eccaf29b949e13db28ac675905aa551b610529c7e411e8862098c7bca59b317e41cab02847fb148fb1b048790a41a71a23f0ffa5a4898433f8c9c61327978c26d1793d1ace0ce1874068bdb42a9246ecc3a06c151e0d2580cea55e397a1))
(k 6 11 0x3b0e81c1a2da348ada2781f3c65408740e679943ad127d8ca070d05c1a1d67a68191149f62665678361c375495237f113ec1d13ec1a07e34f10227d8378cca07030f)))))))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000010040000000408014000000000000000000000000001, 0x14114000011d5049000000000000000000000000000) :=
(br 170
(k 7 17 0x3a26ad38cc486148121bda1f138d637288042a7165a54108dd1d2a3e09b16521c8bc7fb4ca531396946388130d43519485a23e70d46026597d1a010c9c98273488c52a1205f558589c5a8c622aaa188468345f065fd82914ee520c50a0a930c42a8bda2852a525f1083f28e23938b88a47059462e6569)
(br 106
(k 8 17 0x4b3b6ec45311e9a40b18d9ea1458b4646b259f45a5e11b56cf19c315e96623fabd9617f75c62d50a54a14acfac8c45f52020291c8a6b0e6016938b18e686188f43e98a58c83243cb291260b458d46203f6622d51a5c081a8d2594888e20061e2c16471a52a3123be85241a300386432d1035e95050d6525f1e8c9c87a4994dba5791c5ab2023130d5e590a4c52c6a121c43889a593e546099c5465aa115)
(k 9 19 0xca1dab2a2d6310a832a98e55e2873d6462022ec62171a00b9c54a30acfa28cf0545301054d42c4d365b3e8c51c01498523fd9ab820539e9301138e6361c1fb0047227178243429152042a6a51a140c546150d46b58de8d17f96c3111626153886a59499e6f058cc6b47429421d93144960092dac6f18c98493e7337a34e417fc1239398980ff0fe6eca61c0aa8ebc5f96e94c31055bd3e8d0fd91a3fe4162f29869bec0113e6f133146c3938c84f915f269621c0502495b064198c44d2a22e7bb81fb81590a27eaf14e274605b9d14558c19a842a020bfd468d258c8f828a1dd0046ab2146bc0d468a948cf328a45e027119a040d398514209876d9381d05468860082a36bc652887454b60bf741fc81fe710e4e63fdc2acc39baa10a454ca711350e3304acf687f4951916e20117871476ca45649c0122c2ff048dc3a2a398ff6b2042fe710d1ba38f8c85f332a40fd00c58025e651021537d9fce2dd1a83202b2c64382759a382464c6319146a3f2a1fcde858740a99680d6e8085ff6e9ca010ea9854652a4312c7297c4db2430ca27cee854df614876a58c630052a52154087fb2f1cf681c9c49f295c11c58c7cb72c03f51b26468ffa39cf0a8cc1c8a546021519a0a7c0fc9e42a29a4c04e5235262960b55664d4380898590e492da54ca314769)))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000010040000000408004000000000000000000000000001, 0x14114000011d5059000000000000000000000000000) :=
(br 140
(br 96
(k 9 20 0x10632371f00429135c40c2fde034827103044023e6fd70b2020dd64dee6910500529bfec84fad937d48d7388140ce6398dc046a0687c26a320461a887d4606451a837031446ea319010b06e125f408448a02c1f2319146f46c539809bc844184f16245160b748a288dc5f736b39e0f9bc2a07c041327f9f42c5153109ae6f23204960090b18e8876bb6d866bb6d0c046a0186a031704273014f9bc6564e4511445dca237687319289c54a3e0146fd0d1aa458c22d245f60fc87fad558b7ad86e1b8a4720a7685ca639a94f05c17d7028062486b56247220f3df41b8283a8b891c9f53c3c4b00b058a7d006528501fa511f0b078964484b8896031447aeaa3f774050092dd60d144d64b40eee280c8087c15528903c34261c2da147fa0b07814407aa16260f4d86a139e14407aaef0ffc1fc87c6e13c500fd0fabed52028c84c1d28cf0b9531)
(k 9 18 0x4389a5a7c9e3903c3927b0c56fa07de781fb00fd09872d9c47ea53100b5983319c42a2596cc4d4a3458163752988fbba0546216960fc87d12afaa5311e4313cbeb483113150b02c820d5391ed5124fdac124b0f05432a7219beb829459254ed6a30a88461824dfa490a86215248bfc3c0fca594a153ea8cdeac189ba2d4e14a94fc7d090163f3e89a583fea9c864123a2c54fb465592c8e39216f0fc4f1f92d460f7d07d868b188abb8192aa300c1a2ea100c2cde7188a3e350b84be309254fd4a00694e217258fd6cc4a35097c0589a8546036f188a80d0b12a157720a292c9e00a052a425b63051a42a1fc649e8f8b064127315e780492c56fb86710ae8ceb010acd20f7703054138b0560f83cf0f386716f0510e261501a5f27809cc2ac63aa633cc5ba3783f21551b8cfccf4f0dea500e7aac1d152133d6c1fd5a2cbe9217f41becbe2ab16f5323))
(br 96
(k 9 17 0x2fe844e20041e00f6d488e2c76a49c4ca230f9787403ece2230fa25425e38a8c4611823490fb50921f1211804a62c49a25c4aa627688c06291ab2849467118a84ca1d0ca712f45874849c1114d1a37fd0812210897874929e0041b062858e710a44e2ff17e60c8a263189c71008fe28af909a480fd0044efe2fc989da271c58a2e0b87d2c0209a981a9e5e0f83e0509ead18292594d1a3214b18e8588b03f4ca961942a32de352352a008bcca236d88e654b048c908810103f46a8d61865190b88d2c408640fd4b118d426240d328d6238b1ff237ebb587120564c05cdf716390f1187c8410b0c2e1e3127c70047321c1462271902e1227c71940231449b86e05290301a8d234d65295008b82907eb6c27e854046417148523e1887d5f2008c4a30e9615f2951901fa8d029480529370092a01c7030b24c0a926b9016d90ee68dc38b149b20914978e53c19008dd2229047011a92c5c06715965832030be386b236a45c3220d26cf598b80a03c3489ae67acd8b6a33fd52fe335ec7315b0a432c300a549e4a9b252b22f8648a14b8a5447918b329868b589943d960a20344816bc020192e542c019446b5eb6233163a5)
(br 106
(k 8 17 0x192f4584c5fe11a018b06909b512109044f4680694298045fe11c3e7717f89c58029309abc0d4680ce36b6d1a40356b20e2a18317d462cda41032da27cf1a5858a9242f864924989a6dc6058aa45a46d718358e8b3ad43269b659269402d5a0c974665a86c5bd9e112960f116528d4489500a96252c4c2cc4438db02160ffcda4f4ab7a8df4934581693310059322d4d8e216f44d1a84458a49135d480b8bc7156e803448920b4b1331a509)
(br 101
(k 7 13 0xa4b50bf5429b55a786e3f8d05d4a0c85ca6ad21138d93f4485c24a717a7a584909194e2493f0fcaf0b8a91a0101977ca2fb43d29a4c404db53dc63f2ac0a1d459161d3fa3509940497c9e26a1126831889a587f474a2fb4802328740a2f15349b20552b946485bc2feb8c96795b)
(k 9 18 0x1465b658b6bb3899596525f508af22d44ee6d44a5a9c271f989b24331cee0203edda1ff746a11fcc68582f188a4ff602616211ffe38adbc54b101fa8711aa9af07c9bc88b042a2e744a8ebd2d820bed91358d2a85468a00822011588a4fed930a521009144c1aa10f0045e3b8bc0226432905917a889e19008782797d2cbc8659a713690b15355866a824b61fdd89817f83cd61693144fc541ac04b61ffb8c2da45b499e42a0b4b310170efa2e03f46b52a8cee4b1a69c5192c124d2f89c583211349ca4d07e9dc15804ee0f6db1591501665079244d3602a32bb05c6e9509448161fddb58986d1fa6f3d6e940f2d626160bfe16795b690d6a74285a5988153f10bac258a8852acb5f2052aa114ec81510a8c2cbead438280b10862c3c715388452a123c814beb650d8b799e33c2e549218b793df40c059ac0605a4d12da79810165f7d6f15a843a4f0e62fd8bd4e962285fe042a22f07d7a58b82f329087e21328193dbc17019bc4e3f31214e2a35089cbe008f27f51c980d0097803161e729882f4b4693c920f478c5a45c5f22c6292a35093c0c2c554caf1b25f57fabd22f2758bd4e3f1dcda8b17934024f2288abeb1082971e162a7d38c2a25eca44fa621582a313e885163ea383c0bf2260fc85a58c82a4fd9002debe062d44cbeb150802956f002955907c9b2c45313651201a9c2c620c40552294514c520115b78a5014f150563)))))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000050010000000408004000000000000000000000000001, 0x14410000011d5049000000000000000000000000000) :=
(br 112
(k 7 15 0xed508eaee17fa2acf2f8be391a9bfabf4b9688802111a80207e8d43e5a9a047a14368d2a8a12a3b4825420282c7617c6635132d50c38010950938b8221684dba954c8140aa64b40a0fd4b1a9fd8c108ba5496391e4622a0a809a4151155)
(k 9 17 0xbfa9907c5f600bc86e470dde7447ea101c889fe5720515aac0c0200a5928032287fab12b6a8064d1fca4560f4563503110ec522b01790aff3910ca2210d25804519c86511631d8192a842c2ac0c2e558fc4246a9250044f92986020f03b93b455a840c324a9a1206a3c014b134770f3484465864fb0c3f0b8340bd19952c44ef7687c969a05090210fcca96ea579dc1464c64e5581e4703cffecaa10cb560514849dc3290a84524e0644aad42aa03c7ea3b100984962bcac860a0048209434bc1fa57c80a35770bd4e962e55956c1259d9b469a15512c19258bc722e55aa8158c07e8226fe81fa776ad190a2b6a9dc94aa21972d297a1030b150fd125785a6caa4480b238692c090580bf962850f84c069b2bc9d9433328ad1257954261c13679565494c4b50842f288742464e60ab182a09170bcbe229901f1388875ba5f508cc640b2fad45e7c13852148ee1c4e1621170741d1f03e3b52c3190ec310540fd190b10a69ba1308424af188aaa808421d17c3a9ac245c4e73b905c160f97cbc5205988cc44288849c7f909d6a213b4d1244a1785c2a16215517c3a05890661d0b44b1a58ca4d20a8c4e0517c32331c90813831281f930a8cd651834144f9e02934647510854dc508268d942c110c956248913e375a8670ed10b2fe73cca760609a54222843a33048c9e82e1e2ec9a323e0c91872c603352d05661064c404961ab0c1619019012b5c9892c1433619da3f804c2329a0a58d3e392587a6a01112d1fc4a0c8008591f3c621882d5e3987292d035b))

private theorem closed0_26 : ClosedState 0 238 (0x200000000000000010010000000408004000000000000000000000000001, 0x414410000411d5049040000000000000000000000000) :=
(br 144
(br 118
(k 8 16 0x2119d14222181fe5ab902b2144928f462093d8c81208704b432462e442452f97211011592826620f57212453d968a451539224753bd8420104a68ac64343db9d669b078f621048992827a2158560ff1911851d79fd7273112696a58097535844113d9343092c44b464d477c934046bd441fa971324a2d4b25c0e6a6725c9d8c4b538622576dc94e4b89268d147358329b2587a141138864b4841128c731cebc94849c07fb1e4e2d1b03)
(br 154
(k 6 15 0x168c47e0b82d0281fac7188ec4f9491f81d0becb68dec190b83c84346384f838893424f64a1ecc610dc83968c52c171046c7907909dc5a3103)
(br 96
(k 9 18 0x4201c878226b331d06161ff6321705cff2ef13bf96619a68a2272388822086a222b9f3188392ec6288e4be21174902d3e084ea1618ea217e60e318f7aa211da32d44d5a8440e551f3180708a19386e360be0d127b5986c4e0727c9d83605978cc4d1c85c21abc1d8e2931c64394df3491cc5213b541e8c2aaec664926f98bfd049782f10a260d664f93b0220b49310139c360a70ce6022128c1dc70bde6450d7b0ff2451ec5f60847482371789828f6069042c0b5d83aa816452a98b08e2612e43b9f00b1dab363f8831f3f88934bc9b3f988927127c2eb968bf8589a1eca33e0be6e4f349075f8c46301ee44e4d01d246227c9542c63038cc62c226059043e2107f372bb0440a41f3449568c07f83fa2939ae44663268ea58c217f832120b8323b012502243512288cf419631d46fd4f98c1e230f8a2612f8043b0ddd87627c8fe7541c630c976b90d268e816249846ce2620788c3e07f81e230ff98c43a03b1a59a81fd0085c5227028490b15624c40c03309546e3b0921e0b1186cc65e1d4f)
(br 112
(k 8 17 0x13608ae58e3f13e40c83f6c757a583524310fd12165feb08988a9b114161a288848a022e11c6292309121713e582192fc80e4913e5c42d660393fe09622058385c4c7e924a04c9ff0ba4cdba8ec4b358ec0d9850c4505898ec5e8c21a481730a1d1a6c2fb1245feb08c20d170c89828174d0220e3d9f01faf109f23ba48fe4f2611da5d46960c946ee6a10c7661775c82b18351091c3e7102e3895463b55)
(br 78
(k 8 15 0x28aac021f118fc721d0020fe52e013f0015ca5837bc6c1c9c608fc8d9c01004426e0d08ca7238ef041454e0f3e734b05c34449a122580423138fc3e426a8347e6d1b0dc24142c41fccab25acd3feaa3546d563912c42289adda1f2ada86c0a12108148e159548e364e061eac466471092e1ea8a594e3f03e3f95393fc1f5383ea71b0feec044c578fc1d2e2ac4277b10d01c5679d8808b8361f0b81fd198987e289dd8c2ed53ccc6096ad786828d6098b8266b0bf4140ba3d56867f02d3b08261faade7624b752140d42b68b5358d64ff07d50340a15d38dd840991ff7677ab030b)
(br 98
(k 6 13 0x1eab171b58283074301c1e122703c07fa1e86171481e3f19750860e6d608fc8c04074b224360103c368306c1e21058170603564b1a41d541555e2e1fab4f25)
(k 9 20 0x92331248a336100886af5f8bf411fa397e4525a7c0a35a712c8e413ab1c0c5dd5aa863af85d148e1d11cc635050078f0aa70311b3ae3aa856055f80cc6a72aa097e42ab681d4e36b1c9f23100fd148823f9072bfcb9832ab1c4f94b71062c23091c620623bd4a20fe4d10c9843b7e4ff18a5a480b8bc3a45bf5db08475f17b641204818860ac72ab8a785805538fc1c62552786b11b6b9caa016bd3c3fd18a183fd0189c110b97ec74b2f08e290b20c7f2891fb1c9f5c90c56061fe8387e452882eaf90d8411f8386d7e2febc443030fc8adb44caf0c79d5a6d0449e4d11dcec511c18e231b307fae769431f812891086c02030c67e2891a784f0be41b630fe4fe9c160845c322363817bf4f1ce3f90757a589a49280ec123ed2e832a95a052aa787fa3101c8613499b3ccc6158141097fa260891d4e2e0998d360a1a1590a56868ba78ee460843fd419dd360d886e40b27934f7cc34a1b18185ff57844ee54826a77aa6fc49e0fe71cbf20744c3f9638ff506964a12c7e5f900c9b36621e25bc40644d065e313041192f9d66130ac461e0788c9642321079c090f171dc0910d58c40c0ff64115f3ac43c55a9c8e06230361e23148b89acc1f217256e7ab0e8465e9e924a27c805c07621eb34905c0a13e50617cbbd6a060187d3c5993e49296261600d824b2cc1f96092eac9e4f913c624a9b07aa8622313cab0e8c4170c87a4929f8a70c8bc0a311b94e7a062362e963f109d4050840a75c706cbf2aa169b617f)))))))
(k 9 20 0xc47c4607e8889cce269cc5c4d039971885c24e606c6e12fa02434e6c38e1341fb09398e611033fb6c9ca426a7c3418b4d3e06733fc9986394c882e01948e466e60a06f923eb3e8840ff15f277c934aa720f43ebe33731ccff3e0d8ea5ff109a6315794d2ee63d270c4198a515cc04aa9c82812534b8dfa851487f6c041ac7a310969a9812d3191b6c609d8c024a314d1d0ef948869442201fa635308cb803fe7c161a57864d4c47a1f4421207fe3822c34b87c82531881fe2287f6c456d9e808380909a121b1ac6e7fdbe81a7361c7292fa7c6a3980d84809ed221cb980ca40487c057c2a94e98284251188463d14d5ed31e9a73e02be7f90348e53188fa369106c625314a441fe1488a020042ca63507f8c76c08cf824f41c531ac6e11f9ea631db0c8f41c9f398e4ff26986a9f07148641476ec290185fa891081cbb628bf3a24ff84e077d0c4111e8380a520201c0a1201082121b4793b284efe0285cb1189f41ca70e1c8a41381d250ecf7d13e12671c9a849091c808e879b6088cc0a1914818030b94c243207c7a530910838bf9050101c322101c9225650f002a67108cf836210080ce231d307207048767c2fb7b9930c72633988aaa679243e7f639ccff22a94c120a0894c492fc838aa530e8065503ec927f919e1bf4e4048a730e8280a3a8f4a2920f76073e61d678220e1787273f36782a48780a02c049a3d2f1447a0e028aa4d1e978740edfb254f))

private theorem closed0_27 : ClosedState 0 238 (0x200000000000000050000000000408014000000000000000000000000001, 0x14514000011d5049000000000000000000000000000) :=
(br 158
(k 7 14 0x3e498fc946a169c8f287199a4348973c0e091689c046a2e0bfe2e250e9660fd97d260e2a4760208805bc6a5a1785c0b5ac60081d0256a040eee0740534641babe1f1dc5bccb4270287c7a1916bb73c278119826849308a6fb25934222d23af8028f1da4c32350bc083525928382d5f3904542b91e95625398c5729601f632b9350955)
(br 138
(k 6 12 0x1543b9557e4d389380267630046e7a322199c2e6aef05ae60340502371e8c85c851e8a819cf0a824ca173533)
(br 96
(k 8 20 0x1d1bed5a5f269e89a153169622671a8ce47011f044164d1c8af6b85802354d12c6a223e204726fb4f80423da6648805541117d2c021d0dd9c190342ff153a914d41c808d4e3b60e0c8cc5c32a2c457e33e4e29a45aa88211289141607454eb1e6d8ec3a6a011d42487ed161d154b072708a150382aa265110e9cc51138cc3ec339811394701155ae275c83d6c998c34097c4f5e1f071788f971328884e1138a69cd2caf54a2c72bf0e601a31c9c4cdbcdb7f1da37d816bc117111622dd1c83e5832715f8cc330df63338838bcca96238bc7c72733563032b97599c8e02064ea3e6a1a9286a3a09b6c733e3a944010eb1a58a2f33587c0c99c043ac33919f6c3927e4f443ec3257b888b6cdb7f1c8023935633387)
(k 9 19 0x21cd2723539d18240042226ad69154989c088055a5f0b82c4c4d089dcd74b829384d3885c0a2669ed12d46a71aa340a3e06a3d22a71882c6e3b3d0345689b4816315182a730496c147d0e458ec6f0592d1613a33d331906a7212ce24abead0643b9c4164a5b4913e4c2265c9060fda3c96b93b24801389c8dd1a4b76888768be5c4f24a619305fe7506a963ad39144d36310742fe5c75e0501258770118a49c56c7c0b20c0a0b250d61a04434be17c9296cd4578a96c0407f8d91df98aa584a129acd44fb122a9769dc54765b4b08e6b028ec54b602824e3ac829b3fff040f94988f949dd817f44c042c0d09ff260a10a352c0dfe8a478d0c4041bfe352cc3468d4966082fd7c45f21ca346a2111c4aee1140ff390ca3e572114044a8d4591c44f320a5adc383896538086529c4c62960f90c2c1103e26ee81269951caf3b151cd22229ca04109dc1fa393f8d502b605e26811109a1913010336f38899c857b7a9ce2471335151705feb8d6c3e76250ec1dc7e1f93b45924cb475b12868be2fa4d249f63880211478d10fb40bb40d771d47c4405a4d24760e8f97c6409226ee326a03ec35009d9c49d2c2582cbeb3228c44c761f93b08a29b678bfedd0968a31238be44525a2c4a27fc9feb70e0e0962f946c3834926aad64c455393feb607f3c76209c88207ea9d6d02664287c714beb91ab9389391ace0ee1a26272e47cd454158c139c4d336d5032351c89a6c15f30607cacdea8f4d92d18af0b3681d841384473460705f18c4518c85dfc23d2c03c69b3b1555))))

private theorem closed0_28 : ClosedState 0 238 (0x200000000000000050000008000408004000000000000000000000000001, 0x14514000011d5059040000000000000000000000000) :=
(br 200
(k 5 11 0x13e731ca5400a7f43047c7a231939ebae4814f82e5473892d)
(br 104
(k 8 17 0x460d44c3e165f87d262905d9ed4050343e321711998230194b02931331417a503cde4b8fb503f4d0f83d4a7130acc4c13430b027af4bad6942f9551505caa61152521fa519994030e42e27e99c3800ca49c6aea930d4ce1930c324e2a4d854cc011982837198ab080a0108cd41a61ebb52d2bd0e55158fc1c02c0cde3f19e1ab43207950330f88aec64aa95528aaa539866ce955d8190e77caecaa950789)
(br 100
(k 8 18 0x8f1b968bc4d064046a91338745e170055454168882e2315bf02a1d2333046d12d50b887528c66a11372942aa0ad55ca0a14e269a5503150b172d73381be6bc0542bf30926ca86350a13319139aeb9088340423f5338d40a1183c52331713005ea24c03463b05b68ed7a8068e2c6a0cb3aa8a8528325296910288e2c0688b5c0da56506474b43296b8da8e31d4460307e54a3313153f39400ca46e212d54e181fa5199b447e0b95)
(k 9 21 0x19c946a14803ecabed222936a5801070d03a07ec3a9621008386b4fbb6d554944b28dbfa552be43a160852c0a3d4440a0f25154af90b0a4021137f7b40c8101a914b1180c03a703f4df65391ca70300c0fb4b868f826d15385e3e1bec07e9d88c52a79303e0507e95f216561d80a0f01c989ff03f40e3b0b5500b87ed2cdf6ad2b4dc1e12c9dda0f2510c2c6ffa5c43a71f1fd575c64010ba7c328786fd14b580217a70311dda39554d044be4d670a733c48c8cee55c808322a85a38193d33c8807f8dfe32713391851108c8f43a5ca943c4657b283f4268c9c40700a4c16d907e819a8ab3c2709a9ff0107c1a0107e99c0d2581a1fb459942585d16220117f67148eb8c934191d0459ed41783516811107cabae4d3389f0083954ef6fe9380fd1d0b1e20fd23804cf1201fa22291780fd0d33d28396db0c04967301a3e812d53e0ec7c2d0fae00a68c88e089cd4a1a0fdc49980fd5c8238c83821071ec899c07d8ecd703f7cc04ca2aa5351b222011946b6a0b00fd0d3980fd0b9cc165267a50722111046420bdb338d407c643572d91a94a1f67d703d0eb95282999b267069ce240cb432a7c5e26cea6551031a86aa501842a52ff80f03528d47ccc025b2a199864e890799c6a971340f1a8185caa160a4cd2e1994aca3a8546b99afc662c3b6a528cd7f125a04faea53390cb952df8a81f7260522a32b933b6d4ae295a1))))

private theorem closed0_29 : ClosedState 0 238 (0x200000000000000050000000000408004000000000000000000000000001, 0x14514080011d5059040000000000000000000000000) :=
(br 157
(br 104
(k 7 18 0x1b639318af170e58c27ea370cda4a15f22a894266714bb8c82b4b985570c253c82203d91cb190c5537f4c25a2a1b4947a653c87fee36907ff57e894521f348541c136f134aa0d599ac3cb316ca857f89bd0a2937f9945ff0ca1e87ecde0713153f)
(k 9 20 0x588d2f899b45fa3af67d281c7e01fb5782c9a5f378e20b006558c03fc3566872f88447012583b0c471bed5e0735934be064a01ecd620bf44c6180d54012bfc1d5e2ac8858c10380cde95251bc2e8c7f274af2dd11f568b0ee39132a8ed1e930723447a3248ec1e1f19cbc3525c980ade0fb28c832071d91a0f932580ade2f0de4f965750046f17e88dfe8d32918198d348e40c95d691a3e07c311deaed0088d2612805bc49b2878184b7a8044c00a7c6a4b558e45e46318e201778983c143a51875a26c944923b4b00839281f96f014460f2f9bc657fd84b25028f8960fc5033f00a8f072acde2f1bcee0a1e884a2770089305479bec1c348d1d4d64b15f24a761d9ddfd4aaa0448e29011dc02294b044331a07c3034965502201548d4ce324b99cbfb057707e32af94691a432a8e40f861d1f104968f0ac021ddd51e6f37d86877379d80ee2aa19d4a028f3a80239351f0640a818d630ee1a52aa94428c34aa8e51190346ff798283cd66f0308e0111c02aa033fca6858a8328bcde32c3018ab3c055bcbc2e0680a564c0bd28022a92fae4d5f8c97ec6c30349a3d004526f8b03154a89645154eeea0aa1c142e52e7a564c2dbb421c9ac960100c0ebe8105cbc12cd4d54ff838bd162699d943a3fe180c543fca055e291153e4b008397e711a8e58d8614818125d51c520e209792cef6fe93e071a8e80c552a16dd2d))
(br 117
(br 96
(k 8 15 0x204de4d37d80db62300c0e7207f6c22810b80807c89c9d46381350e20f2a004063237daa4ce850e4019c80464008e41cd411650d57c430cb38f8ce350c84419099bceb06a4a96fc0e1e04465351799c7cdead23150e8631180ce42a7688c3edd0ab394a52b3aa46f9488a287110100e0133834be3e35c0cde7209a1a3e4b4099d8c644d0020fd0593406c62310a230383f5224fd43ed998cf4588a452a4ac09945e010020ca590adec6661d73)
(k 9 18 0x15aac49995e4722b051e24b1f898960507a549ff589460f25bcc98b80a4bc318c014a829b6391f231a45fb1fb2cab65d8954232ac98188d3747e788a3151d464511b4ac41e25902030795fe0f99317c07e9a86ace1acae58381a4b019660d01ac402a2d1a841e01c6fd59b14134983ec46e112583790b0ab55111c81c0210c059c07925261f1543f56028107c0a77c802a50ff99c81f2a809180ff6caacbe061d17d94d401a4b5e1eed0e222352f9ac0c01388ac22aa9a2a9420382c2503aaa59ac8e3b690e422011a919345515af82239118ec4b2a89677261a845b267468e42c232f1f09a651d9540e4a0281c4f91d85a843c6454730a8c607cb04622088ca0451269c9aacb1fb74ec0c8141a952a1d398fc0a8ca952a3f0732a583b030e61fcc185414111fba876b10a9183e4d438c8080395fe263f1d8352a4a00da4ce0141a39018f8c8ab742c0f8082f3ccca350b3c1ff895a495284cacfa5006052bfd5e1b93febf4a09ac42ecf509984a1d232aa560de43fc8caa3509558d2a118e4ca95c312aa50fec4954267966883c6623568ad692f833396c97c5c0a233395e6a178d302111c97c4632260591e498efd4020bab55156f))
(br 96
(k 9 16 0x292ab9b6c723999ce2db4a8e58c2f458e4bf004e534d70885528a592ed70107e902af9190e832e526b38a89612d3425c18f8c50207cf50205730176d2a11c2a8272c60692c1526845844d3fcaa4012392c0e93404227f9548f872630504fd07ea1d3fae32660a5020150bab6c259d8c4016ca048e32db4a8a58c19ec30ea31d8688501208f8529a726da5452731cd2916330cc333935a691600462711e93fe390dd70291c6454ca060089a03334a94a0a80c0a669563004088c862c6666517a547c190b88eb95781fad7548442e317780c9fb0e6a0d7459be4cf91483f46632811c831b6c7dca1d21d4aefeb07e92ed7145afca1d675c855190fa951c052a00b0d020f8ec113fd83e8e1d6b81ad907fc8e66329552a58720048faa310e8a8bd0233176720122b6c622f1f00fd23ae5ae4fd873507)
(br 144
(k 9 19 0x12d1a050b8c94a4503885078c80472078295e6fb0223281008027224ec51e6fb3b52928691a17fa321041e26923b070711913038187546a48ec147c3b019c51e004de336c9445c810094a07f92b6466062643e504b83598c8e425c59446d20a249fe931300229188031203f644ded9005ada6948514a9526313f9b2410655e0515ba89b080a02baa4c17eac41e60e2bc494ed54515f9e4a534f28050c89b781f1580464231ace4699d0218ce37e33004de3339004645c408e4ec25a346472e22b00a94196b55017415890cbfb1103fcd619008cc0d340f0daaad231088826b392bc733e4d0083b550a26b553d268a9af09878da3100472263e32122322b12c3e3918b5c055401fe198100d58e41919804c45caf3882b18756100a943936b585507f8cf940119a681100a944c7c0c288c85c2272bd5840786435cad109839131f490e4ee0ee1a1e93253b0707c0fb078ec3b011540c13e5c492013789a19a84ffa2c5e021488f93385caa9aa7028d606179d4d64b8119002d21321bbc666a1da11b43dab0cd66f3688080f9610f5bc27f8a2e500a9cde3959966ee2e7282832390e8f898290f83b0d3d191c8722fb3591e4523874e50fd3898ee290680229468f8281aab6aba8388d3792c1d61130c2323912d4e4ff9d4041e4c0fdb43a3bd5868350d72c680ca8804662e9a28aac35e5034df6028a21ada19bbd5e9ac3625383503e41fa77538fb94de0081fe6b52a694e2937f4de773903a3)
(k 8 19 0x17edaa9500751538144c3e23ff446d8bcee6dc3834b508a1db63927ea5c1fc407a3c0be257fb3f4fe0e496666baf1163fd8669a2646ac5b43e074a5501117fc4d8c551f2bce21729044730e589b426666904dea371cad7438987fa0d2ad28cc1ca50cca9883e7f30c27e83b5507661fecc127e916eb5557898afd517ed66d16d154dad107abfc3ac5f66aa13fc013be092c4c55368183ee4c430294d4399966bb691371954191d8aa0945eaacf07dd2a564dbb4214eb30757a4437a9f94061f07dd28bfedda3)))))

private theorem closed0_30 : ClosedState 0 238 (0x200000000000000010000000000408014000000000000000000000000001, 0x414510000011d5049000000000000000000000000000) :=
(br 170
(k 9 17 0x1d0dddb2c3e0e9707d659a4ed0e25073986932cd29234be83a19fd6d2a4fa8ce237f8c4219d8c4967a19c5e771373c291a4b1f1bc620449a7a1f091b144de398092c0e8588b0bd5610340092c7d0b167f9076340d07e2c3bae5d8449a5d937b4d7268447cbcb40b1f8765a253483ff06d842fb129e4d286698342f3b9497cd220c5f22534b881f113b83e16923113071ea8a2285a450d291142f4596c28d26b108a51c76068766f188b45f023b9a8d88eb95f170be72010f88f900a349a00eb96879390c8ee522ed37f0076739821d7bb8c80b19699cc190d132919d32408d4022ec30a477148683f63236004d5a6990311316a4a8c963b191f0528cd3250b5c439e303d0b51b0b04e21848616455989547161842c4b5605f2e2da311318631193881660b8852198b189c80b189c804e28d677f551536ce62487baa3a95086532347a27d50121a0fd9db02271cc7a6b878b2d2344e29458546ff050a50e270a4ee871e8e87f46405054150febace60116c58b802294b8a201148b94da6cb65a1)
(br 158
(k 7 13 0x1960c8dca62fb028c60fae412008a58ca6aa2a82ff89f25a75011907caa25051ac5c3e802cb27c984b40adf16005c605792a9f4120dc1655c12d0029317028dea32d992ccbe715198c325525cfa1)
(br 154
(k 8 15 0x96f17084de7105035ca2f239028d20794770d008b9260e0373c961733dca973494c2e0276f2148453b86b954ec66dbd44e0903f419e5008db771bfcca850d1703d190649c318cf287ec1aeb42468c6de01c6ff85f632523bae412192709462360a01c110d72b18227a6c9bc128386a349dd4544310c5402053636da34bff9e40864e23b04a19de07ea342ff89c67cae4e2f23bc9e784f911f2010ffbad086f6314b9c545d3412c82922aa310d460775508f89a730d64b4d298de8342150824b2910c9c73259ed19823e18e04d6270f90c6f154706fb0f9352401c7f2923b0e8e7c44bb187fc1449a923363044663f46328243fe83f41533b6cc6c3cb28c377d0dc7fd0d26cf8427d1f43af2d)
(br 138
(k 8 19 0x3a3d43c18ccca1700401d3408cc4280a04142e1940ba6330b9a80532e9ed8ee753688b01028a85c9d8c34c9c02812f9cd2d0a01fe963d3e9b8150d5a805ac46804545c6337a3407fe1ba817d8a8470091a67c81fe4375154d05894a6ca0584e896b84ed7428f4957623e57643ed4394f4c741020115d7299e633776301d77d34b9381d2539aee1c14644d259cc0234d8c52011866b2969836024e058ec96a312b98a92554271e9d47f1690d8caa17c12731ab783fe79779c41700874cafe16801168c85c4efc543982a5ac610f4d572c731a846805b42ce2aa431ddbe5d9c02b99942e0f848511e8cc3a04f235cf)
(br 96
(k 9 22 0x6f4f87a12290dec111afcf3f89f779fc66170d07a6fe8035e32ef2a9c75d7ec31246ede004e24b468c86bafc641feb91c90c9c00472323e27738b076972198a4b00eb8e209d061f0d37cb85c44014d192f0657e45865bc6a8d670330bd72680fd46c5816972f6a8e8520111c4417f4fe6fafa301fe50d3e1a8d5988a8dc594810c90c0f52445946a1d25d7e3b32b984bd7b282ce21d270051a08b287486ce2bc0486353930476493290c9f712f0d4ce1d32811490ecd9aa3338d19549f222c444e0d8644f521700832a93901289d7a4afc9f712f0655a87aec62a4f87fb5fda44011f1397607fa3fb41e8944d5f7e1c89600a2acd94e28d1db18766103b17868aa04de0fe4e267330e8c9162f0df464ac68635e8d6ca7a62358d8206412550d37a18ce1c1b0f9544a0f83e16260983fe04b0803de4f9bf4390c8ec39f31f35005a6289544a30844a226321c43f93fc9cb180d1b288e41ff4b8f3329a9da559fd72bc26024e71994028d27c1ff31bbe4c212c6a27492a8ecc3e29f901fe636717c19088223e1d02a910e8c822c6289847687279f0d0550e39074191bf58c360cc3c787cd50c1c3b3883f94f865720d8a42fb098966cce0ff897e93f2a307f4645573973f8aa1f07fb03ffb41fd1be40233ae08a3efc1474ce25520c7c445f00a289651495c8012889444075597044ce17e4e4391dd4df82f0e97e4cad92887f9392a502351c8df2e3aec62a01f116b8223933b1a4bbebc6fd30d42f888d58c391f04c361f190743cb)
(br 144
(br 106
(k 6 13 0x1ff6b8bf27f6100133bf9b65c9f217d8fe711d9aebc188e5c4fe43130b4d95e8d098e49411fe057ac1a6c9439e3a3)
(k 9 17 0xdc373955a2c250044b13af87c4c2c435f805343725a3403ce0f97e433112c3e5e21a6a2c440d91d228b1100a34670d92c9c1ea887ce5dc1dc6c347517824164e0875e1377291ae9705a492c76a31f0505fe096b861389242c3fe28866470fe60c112092d244524f193e03ff060528c68960546a480229349725fe9a57d84351beecc2c4c3aa089f33610d36bead478be6b97fa32651c8d72282c1fa7701130263267292b41044c34190fdacd246c2fa499436013d4260167c3f61d0d869392838929b5187300a29467105a08250b37a8c0bab17d380e0d219bd1c4c010c81b7e43039482fdb9c0ae6519046ae70280810899d5ce9a6b8bf6e75f04c34e6140e75d5a34a1a6872ce798946632092260fd885340a070d2444a6f18aacd46c5cad07ea71d97e4be099c8be8d0085df9221f53a182507fd2c5e350946a317717cef1a196af6138a2811008bce42fda72380cb28bf4ee09c3f60d49124c2163f4b1338c652506257fa488ec2163b08d130fbb8bcbe013649d2c2717dcba838452386cde4a3fc82277388940b2381a22773790d24a70597e8c4c08a0a04074083f6eead2f97e49f378d41ff29c8d711ddfa695e07ec4467722e06ff3658cc4d5a1c97e52486650334b1319632c0d1fb7fc4d7fa9630436a724b2c4d94941ff829d7c4d84bf2160e0942c0d89b781c8bc0e1633134d83692252fc8b82f835141c2e0d81ff4b3f00754a58985b888b132184555a9c4c5e8f5c77229ccce0ca34ce362919c52d30a52d1a1fb1dc0980874d477730047751390df6070593868024b0068d1a3e139ca6a1fb90563))
(k 7 11 0x1486c0d310de86d22f9a83907dca028f659d8220ba3e7c31393044c25a2f041f927c8ee1c189f8ed9e36da4630e0e51ccb3b0d430728c1fb0f8c467c390c760e12e98326981cd343631fda6431fcb05)))))))

private theorem closed0_31 : ClosedState 0 238 (0x200000000000000010000000040408004000000000000000000000000001, 0x4414510000011d5059000000000000000000000000000) :=
(br 170
(k 8 20 0x1780ff204124fe814bed903fca786269bfc091d0241e231e814bc640b0193dcc6a0f4362302b2d165a1e8540f4c1d1783a16269083ae63507a1d6597fc060a8dfe0b88cbce21d4356b4b4dbc2f93412321705c32e61f04f2ff8ff2cb1e94c9a6d030fe9b39164980fb716eb2c94498787ce20244e515987ce2364f1ab4cbcb40c8ab4c1565d884ed3033b6d313979697fc169a60667ed064ce2f61939a4050f0b0325ff065b65ad3658365b27b4e2dbe9400522bfd5db2cb46d80572bb2d6597fc29969bf4cd24365)
(br 118
(k 8 17 0x1bc5e333ecc84ced9981e1a8d2a51925156794c04a2b4606d280c988afa42065f5aa25348ed2d0b4941e69a50b1f4522d7302e752d14a031b0fa24460d8143e4a0f052320f11c994ade2add1cc6a667d09294150322f150b97fd9e420b05c4bb31e851178a9e5343e367d271c63d345c76611e0d5322acc55c7125a0b0dd220d3182c2128c04165ff08416a67182e264c2999c3f92d198022681a24a7960b7dd3)
(br 76
(k 8 15 0x365c63b51a64995b02e0101afab42fb083e6476fa2308c6a00835c6214dd182c1e09223635b059689516898860c0185c5a5b10e18030116b3853211145a3732fa059f4ea398d54c24cc0b02c06c3522b6450497fa3320120f975f393dc6b36887866265a318b40293de45b0a3782c07f9cc0233d75d9fc4c3e1982c3e0c07cb449e5b25a50bef24f2da6c2706a24125983d3da222859aeb307e5762d1303f22d48ada6c4caec6d125be3a593)
(br 167
(k 9 19 0x47e5955c6a608c5e3e27630c8fa250d9340c014887a322a9f43f829575546c62149a3d8b0305f6d031ab48585f229345a631becd6e60c83ee6d32fdb40f07f93ab0c4e820f2d3683217f84a1f973f817fb8c2db55463168537193c2c4ada12c58282177498b4a6461ff0117c4ed909d26dad30a5a63e1d17253228dc2d32931282afc1f1a1054fa621865262312b685cd45455077a945178dd841ce5cdfabf04b4c6b80a3582bf1313ecda2f251cc4e10a342ab109dfd7eaa0b9049e00b697d8c2ab18c858d6190042e4e0f9183ee200979688e694c826da02cea02990b4d31619370308c062f35a500db62f8aa0b03d31494a08d0cffa6278a65cbec669a5c0aa6487a6972d1dc4abf55190941e45171ae7708c9e4376b19374c7443168024c9dcaac7a6168bff4a1081e0a2d1189a36325e0b5fd972a6995426a9552991d929e52ecb2f7134c46129dc8aaa0ab65325f11421548f48a820b552948cbc21278eb4b78b916c4f92d22b782d016580c6f16bea086fd754878235f05026027d0fad5012d1f03b53e983f205030b8d403128541e050b6d33)
(br 140
(k 7 15 0xb6d308c3be98becd2013e928770300c2e5b20e18154c49059f46375a0c127d106642a1fc3388496f0f8d8fa714b8042a7327c8ea1b0f2d0155119399a40a8cb6d2aa31682ad34d06502293d030122119399a434034a82c1a1e0288c2b961697c12022291c5a1f7d13)
(br 148
(k 8 14 0xac5a6729357205884d532155a41ee60924c5ff271714e550b128bf4bf1802db0492857b49f270dfe210489caa750f028c8bf132a827d315fe2a32de22854152736c6fd138d833121f2d05432d3298b48c030b80fd0486ff63190045e4e0c89e8c534b93d7e2f7303c010fe4fe29878e2d227061144caba60bec01e58fe49e0592e0f91500273d300fd191534afc4c9405b9c3cb6230184f008a8340605fa27dbacdfa032551aa802aa92a6d060d22898e6018cb4c264c6300812db24402c6051183c640f993987c8d008bc9cb4d35a8045e048a2360b556f8b)
(br 100
(k 8 16 0x362113c421d0ca182c014a2164fc314aa832c32782c633989c4602c9a32991be4e68668d68b4bc191dbf1724d22cc894a21b0965f1b8bca29a320a214e5a0cd1017d0342cbd545b0bc4f1787e41da96305e028f229546c736da2ca41455157ac6e0cccba946412a8aa424626b5c16553b81e985556858bf4aaaa796d962a84e46174a902433b4c9bfc1500a0d26009cc9e95134c84f7965b4d543ba4d54eaa9192642ad3232f2b419e52f8eb48254c9450aa31b4193c16145324a5565978f2d321ab5962a90c2e4cbcaa446cb2f6971)
(br 152
(k 9 16 0x283b97f582992302b19ce43134dfe0627912e21b550864fac5468b608bed8c0653196258f2283253d514cbc37154964ae38b1b00c3a20b5c122a89ed7d52f1062f4402b442707c7125a0252c0c8ac693c34aa9bfc139d4365a1cc95223b895a469138846554144f436132d2aa982d2a80b647347a69d65b350d49d8d4e5e0a90aa6418558c152b5220ff9cd2ac6823a0094c6a730746401458749c190df28f0a83b064539b185e3fe9b4e6450e93898a6e36b90d764f9050f443319447a4e950a5a4120498d1bb60f45f27278a8aad2138bfa9a6ff030b1540a4958212c8202774fb496226aa5e1d00c2f1078a2fb4a80c2990714530c8ecce88372f4580c2c1b97c9e5e430f433325ff6096be8993ea2c16114965e8b2da6446c65aa70b4da8b3ba0c7c0a89d8c462797c4e3a3ccb446778b051f43527a44a6010b0f89e0117c4e0137ca3ce61f8b55053ea774aa641181f2f5530a4122702537b4ee6ff0393)
(k 8 17 0x1183c9f16154648b0e938d46c190d8d624014c8bc6a1d0bd3c2f0bc968b0f814aa0f9540c6c9cb909c521b8b2a874240e8bc6a9e39864aa1312118e69e83448c1259180f44030282f014f11c4619388489b68424f0f2514c26811b8ec2e2f02e2d02b94965e0c65a052f03d7e6961c685a05259bec0103811913c2e8f318a51a050a474008ecd6a21496978012f4680c9e1d0f730bdc4389483c3a2f39848bf1b1345f05078cb0c37f97c0c0cbb4a41b0155271a8581ebfb0464208b42d6ae69905a1a4e4f1823229066fcd23a0bc96210c809020b25b98020092c2d6a4e2a96a212a8693c25321b8b03c46270141e231aa7955b42d5cc6a272d0161a372282832050ed39b42700aab083b8588cda1b108c85c1b990a43681010393)))))))))

private theorem closed0_32 : ClosedState 0 238 (0x200000000000000010000000000408004040000000000000000000000001, 0x414510000411d5059000000000000000000000000000) :=
(br 148
(k 9 18 0x5e9b3d260fc815844bf6c1418de8b93d30326706cce8d78ea809c43f94882e9a215220a0c8fc5968e2b326e7b7494190181943968942c170fc66cc0f81a686675a6c9424a619894c3089342e3569c6dc81c93822394d1a8b82e2908818660bec24642f934b54e7c14d443e03698a6d31cc3968945f0462d2ff9a64a031903fc23671a83f40b6a54c7f20e5ba0a3fb314d222fcb6a4729ac640b4c158081fe61099e2912d191d65ff3b8b46e0600cbfed738b4c5633630063e0943acc8f6cc439122194596986710c8ac0ca6598b59c2d5998b182fc05a637c91ccec6238c968f816b18c433665323cb0d26db5c02872589fa6913ab06e02a90049cd22bc7fe872b478380300c6e0b47e8839281373d5b780500a4fd34a3c1c2c1f97380e4ada37894ce18269130b073f8390b129ce1c9a224ffe9e04e3957e8b80c4b339e314276d2fe91827e9a41cde038940083816a7675f004c7320601c0c31aadb606de1fb00c17c0c1c2cde728f304da0d68acc6c89a441f9738fc6d2f81b7e780647263379)
(br 164
(k 6 11 0x4e2531593c060779e0ee7099988c621c50e060fb9427c9861cd371313c83b014f85c9219658c4cc336f43)
(k 9 20 0x14b429003293117a2c825a0fc85b2c41a4c4a16760b4520727c9b65307ca476071581856134f710ac2b61038ec1f60180e03390fa45071c8067cc100c764a5a0b4061ea981c2ce703814124a621684431498b40c31537310625308280cc1044764a732d03a1ff0a4573e710898b1c391eb10051e561332c251624be7066105a2cb68c4f0eaacda07e45e03499f4ac01d1ccb2c051692b7847c934223e6f4083ad715872091f1382825089de7c5a460088d1a811eed9462b658166f0c9359672134e4392946a043f028498818230240c0a3e82584c4de0fc82d4c0f91c4f1bfcdf260b39be1d464093c015c90c9e6f1d1799cbfe711bce3961bedc66f0df21f390300ff8715b2cde0187e40cc2a06a4720a33804a646014df68d168a2771e81ff234f8e474716d934225227c230e038131637f3ac5ff5193cde490411197c612fd7e0823c12fc8ec179e719703ec38a4a8c6127e81f732128b4467d204422d118e58f4c17d9cc7d2b698d316b19ce654c07556076093cdf627d25cb33ccf61279c44f905802517efd58ced2e7f9e1f0589f2131dc6aa728c9e3b289484c5df5e4e337b4c167d0e55e6f13d46e33b699e4927d2533c190b94c45b0f6c44b41223edf65c0c91e585612e5892a33799e4917d816059c94ce2dd972d0adf401408e596233e8b74d8dfc4302c3186a19eac30b934fcfac2190be41f118ee07fa3e3d0b391581a7d090259c0f5ae167277158242e6a044ee320fd8f4be23db05c2f808167d388f83f5eac6fe073133)))

private theorem closed0_33 : ClosedState 0 238 (0x200000000000000014000001000408004000000000000000000000000001, 0x414514000411d5059040000000000000000000000000) :=
(br 176
(k 8 16 0xb646ff2f85fe9bfce2a55c988465f038e80b0779134032887a7c46811c4f477c93502aa479450386759d6813d5c82587b23c8f644550050242d322d349e2a83c2cec442101fe43268485fa4b1c45e1d23802111fe42c5f916c9e87f13016923b431ca430925f68767f3d6c8788b6f188df65f231cbda232f8745e3d9f1909a004beaa17fc1cf42f93dbc8d0c431e83fc07f824bf72364d43cf203fc1232ce10874621d8dfa790f73)
(br 152
(k 7 13 0x3188627e6f00c0e160e40cf4006554327afc4c2d360fb0da1a849c8bfe1bcd46f658097d9c5a4f80a1a2d308058b33e4d616166aa0507c82c5a9611e16895119cbe4b059307024723d053b23d11269cc0e8ccb369bc5ff32c4ace37f8966103ed7627cb2c0f8882886aac462435ed33c9839d872317f)
(br 167
(k 8 17 0x7297c3e0223e4be728d1a2d6e301c0a264dc989a052d23c090503989ca07f9962d118f8afe5658297ccb4d01468c80fb04a94291e87c124d0146e181f1a80a349a220be261b04c360a2310824291ea69ca10a6968cb793c5f1881c1887a0ff65808dfe8d038c8860707b26831e40e161e46cc584e41c93522c3511226f90146888314986d0d52b907ad6470283ab0c3216a2051b0388677d98b08481685a4c089cb8a18ed4a9e04c647a825061393a30651fe4f1d82dbd5408a68bcbe07048297684a34645f17c0ade722e03c04de1f2f93c435f88412320df637e878a40a5f1773)
(br 98
(k 8 15 0x38143e408da24da0f6045aaa8042e235108c7c44e637ae43a6a0e4d62e618e555341fe80e510f88c040c83936c2b12a8aa812687c96032617ce45e1d6f212c4289292cc200a4cc2ea0e1c629388c845fcda8b21aa8326f154c26fe3050b24d164597f21cc7c46022ab090803fc1c64034441fd49210ce526021625851073d4588e240f31f0d009846452162102978324d1a814748b038490d008f93645051b2d06a73174f)
(br 147
(k 9 18 0x79bed4428878b80f514888429472040f0d2bc046d542fe81c7a292301c9f1192d72816183c02aa4f12c021a119b8189e034f80403009260b1681c067201dc8033e2498e18f85637c81fe0fe8040d7287451088232f12479883f48e910dc8b1b92cbf35a2c0216728df66f259fa8896008fdac39008bfc8e0a52619cac31ad540d021ded1440618a248eaa1d233b502289026f0d598020a160ea2c0e471bee8c057695852222880c8c8b118044b058180e390540aa8d85e4903fdda00e18de550a52d442f03fc63021d02c92061e038621d0d01c01310fc14a407768c406c306f9016ff8d8ef90c4721a1d471861fcb5ce20e2f4fa58f8c81b1bf50c060041fb5c9ae8c1afb68c0fb5501f0d8096954d60fe83c2c0b0d88c1e25470706c7b22a51444607895d4ac03958b4460f49636c2b9123db4a00819c4c4d4ed00902310e9680219032e52900834c4010c8dbb46ab9030640fead4a5da1b170e4320d8b8521f47768d4351c8440b59a4d84c555340b87cbf21487cbc35a18bd843aa373)
(br 104
(k 7 15 0x2697c921f130785f2e30274a0a6103f49079844ca55783cc362060446aeb04516011fc898c30c92d4ab36089b085f2aa2690ca52a91a522a9e801a5468f8c87211124040cb41305f20f59895c6920e14922bf0c88a0419359a82f92aa1877033971)
(br 87
(k 7 16 0x2e4869f178aa235f85c448d7690ce503ed46714687a03cf88a9407fa7c0e02163209655074591c6437d889ca55011794826a31d086326c90d52114fae47b862f0b87604030084407f88402320c8ba68550649355251d4b41101fe02160e6a365e48f02895860681136aa8aa0f0fba9bcf4642187d461a550700455292681858aa034f39)
(k 9 19 0x30c3b46030ff52c2a81e8dce8ad2051548a3e02716ab1f4706fb2a81872024b2322c8e050bc73621e06ff1c8185fd85d1a7f9018c87802979443a26964703237d878441c014692c8d244308c0eab2a83c44be811a8192be68c22027307f205e2c0a8a031b83c46721d930b9c3a506ffb9618bd4a24a945fb291110e8d4e62381e0655008bce407f90ca50065561ec88c58d4e6119c8764d3c3d45ac45f0f8a4e45e4b14a01468797d2600a347c2507f4a4140c879ac0210211470083c4e2c3583c3f22be4ee3b8789ac4e40c0789aecd6250081100899ce2c0d01985e2430044c136d2cca20f1dc962ce554087b20d4694671ed891ac1e5577008436c9a68c6b2ab8a381f6321e53e57cec954441f06aa41f1e8897db2721c8040101955a4259168c7c556b079a9461301f61e1853fa03fc3e968e6b065662ff46a0fe8f5dc040f27caf9d9110c20d473949070b003110049f721903fd17862a826550b006551100864842e72088e4e62189a42325e1d6f0233fc83257c9e88a445217022170089a172181fe7f925ae4841110a4419010b046262c5512c0a3e455c844460f03fa3907a0114a89548d008f8c80668eec7c0fd350b07064190f4288c25804642c9e5e11c0a323a10a2cde0785cbc291d732d))))))))

private theorem closed0_34 : ClosedState 0 238 (0x200000000000000010000001000408004400000000000000000000000001, 0x454514004411d5059040000000000000000000000000) :=
(br 190
(k 7 15 0x196580c4fd00827166d4bb4c0040187d8e42da6266207a010be30bec1d364885c6301fa12791134982451a39627fb051e932512c028d34c4ff256096838e3933789a271e8de1212e98d84ff3080a2d0910c49cd18a60610cf1a98bf2250b311cbf813898622f90b519da27058fe9b02c5f2633e3181c2101889da77d3b907b121718a8c83188b5b2930646303ec93e41ba3033971)
(br 198
(k 8 16 0xec2bd10ac01190ac8e1b00938584621930640fdcb8adbc0b09417820d9d4c32549a8e341b1040253136125c560b6f6725c0940a18360b3883fc3e12a44a677008672b489dc2c5a6f00c021201825026194d231a01244b46c9c3c8867715c9802770b366a49c0919299b2032193403197102b6f06aa425726ff1444301469dd9c462c12817162697fc5a2237d916e2044040b0d1ddc406270a3091e8b584090ffc4e1b2605b78d91182452322737c5cb9c8755fc84a0f938cea23528941e12378f31a1680b39aac51689feb3078252b07d285f206c96269771b0859360bfd844a0589f2a54d8965ed40107856011e984240cb3e5760c8083c308341e569112849a84301678931)
(k 9 19 0x10c434bc98c4050140217c60165ff1141b166f39025126218d589a6c0703fe162bc1cb4daf121a6c30817f8f65c2c1e3ff15e3562e5c7fe432d78a6ccb2d62ce3ab1c80f824a023a816251b34d2712cb02c4f2e24c2d669b34d069b25073681f1c80b2e2c34197c69b0ff985e26d4183a58ea9b78a4c0d92a19b5bcecf14d9069626c26f17c60c95262f913e4c113e5363a9ae34630c88e4e964d86a1fff3029831913a4e2cb41ffa6c3389d3f20587fd262f904e8b0d499dcb93e3155a2c0586cd5166d559d879aae0c62930b24c893fc9685c859dd12089fe437166d18846319317c81a1b88391fe50c12cd81a6f4da19821ff838c6e321969d8430bed665a1e5761ff378b78c673781599ead16168fb1336b083ec2d4991e2d58a4fcc3b258b43e008b49c1911235cc0149b4c5926d122d5897139cd571a0390d1602ce23d2e1fb00815bc1fc8064ab337934e449b44850c85fb2ede3464c4ff368386d6f03834061bc5fd430389cf4e4076891c07ea1872810880849e884c940e2c6c23c1a0ec31c9391e3e0191803931287623f355847176a128d9b400b39cc37c91c008dc583fa26b3e18e5bc241e8380c019a6f125f98381b0fdc5aac94c2218f48222b441cdb27134607c1b3ad9f2010ff8b78cab188de8947cd82c9427f8525a25b3012c2ab36817cb8d85966f2d931bc129be4c5a04b69c966090d80959c98ffcda6f8b0da2d04c58e49c25aba3a5)))

private theorem closed0_35 : ClosedState 0 238 (0x200000000000000010000001000408004000400000000000000000000001, 0x454514004411d5059444000000000000000000000000) :=
(br 157
(k 7 13 0x3fdc7a587db2731a8042d23c221f0c8386849c5832222d00c685e031c87477070d0bfaa906a9403fc051a03190ffea96f472119c224692cc3050c5d4ad088acea4d6f193182915856ca4a01168181a0332838d83a6552807cb5c4c5e0d589581a650700612256f1895ab11181e4cfc009bca6d7a52183e0d52828188983f2394903294cfd37b19c613070b)
(k 9 18 0x383fc2e6a2f0140806b96c888050d019c8926911d8606e60e61ff03fe068daf0e7b4d21be4d22f038050195b2a97c4174484d1580b2a2c0501994e40e1a194cbed07f9fd2c64390440ff0027f9394692c640e22446ca35b64e43a6a0185cbf110c8d7192f732d0654a2d0e88b2f0e995cc010ad24fe0085cee051681c6417f9c8320c8d25faebfa50d930464a051945ee62fc365e650bcca1134a182534b2b98c81926df814e43ade10c0ff1f0e83e050ecf826e504f5c5615a18b425ad6f03da70386cac5130c454b3e96014ca4325499bc041f29c3e2d89368840c010e856578f6b5fd4aa6328845a10818054a01a58563280586314352a7c44495285206729a0b87c6b408157fa05f5c0b4a33fca26b6530c5210b281b982b07062652b1901c324d00c461965ed07f41581dca92a632d29a8482e33128631359894149a314da311f1fd3407cbbf4479a2c8e17d8c44fc40c7183e4628f0d1e38a3f134f10f8ac0e06263171d880bec0b866d0e8c5e207130620713b18d345bc1a8986f58a3535677ed70686a1fc3e8d13d7051fd7e05efd1a9a1f14c35d69442d893e42c75118843603858b3752688cc43b94d254a0a209348aa52d2b41cdf90d5a2e6304b7e43248cd34755f85c091090d5a1fb074ffa21590c2e9a0d885946410a6b64a200422d165432d6f04463118a26311a4996fcfe0380e360b3f8cc68461f058466205168e50ca1b78331aa53567))

private theorem closed0_36 : ClosedState 0 238 (0x200000000000000010000011000408004000000000000000000000000001, 0x455514004411d5059444400000000000000000000000) :=
(br 190
(k 7 14 0xe464a679398688cbe29826391580107fc96262512c065a32c60365e3918b15465a1a16129ad22104b4061a391ff63fec2c42395f27062e627014a3189fcb439bfe439ed2101fe4e3202806051685b18f8ed139682e51538b4ed891300c3f64fe97c511785cbe4627cb4514b1a8e4063e123c8013f96a9c012ee7d5fda5319004120b42c12720f989a80b8044cc4722b63e5)
(k 9 20 0x6083e8bce0ffc25ad4a2412322df8988a5f91c8a05130b11c56011b45dce1911882171048c20a583f60d32a893fc730de582e271a864231bece4ca0c832c3271c81bf8164b0b84ec61c88e2b137381f880f9180f9c6708e1619739141b23633988227f8bdf87fc940b449822587c568d5985df98ab3028fe230b8da244b118d4290309253111faf10ffc1bec8ee5018c99cbe0589dcc731397ee42705b18c65f23136f17c32b101606453aa4c472e6fa31b2ed3901aa205017b4460d8ff2b51c8c406f11f09002728d04b38392125824d42144b982201a1f1b5a83fc5e14834022f5acf97c65864e1a9cc2f2bd2d4601024029f1cf68c8ed8b0306207f99d1632c3270b16a8b110ed010880c7c4e321707cde460520145938c8444893b184e72360bc423e73065179bec64e6b94b22ce6390d8c40c9311916391b03fe9309dab7848ce6339c485262a1f21112c7fd1c80544651a2088d5137d8e58c28a687c931b8085c5206177e5a00c4e610244e1a09b7df8e6111381fb2fa4ec4193888c2e9337b384e19338d4631397c7f227564b88c523788c960b098c9784e630c61140dfa68f2271684e29033186832630720663711f8b03217bf01fc898343f7e97128584616b192e631f1b04632033182e2401fe16019388efcfcc55fe022326730c9c94de18819111bec4c2cbfe0c8449a15afc3273210645e9100a363f0d2f8e69a4e0b49a2b2f93bb4461219c32365f0c4be4e0b49c6ff08823727319c020444c5c5ac603bf0b53))

private theorem closed0_37 : ClosedState 0 238 (0x200000000000000010000001000408004000000000000000000000000001, 0x1455514104411d5059444400000000000000000000000) :=
(br 92
(br 68
(k 8 18 0x1021a912881917f4bc8e8b1398c520890cf497063106c068d259e68b029441c1b2f988960717e80dbf0bf20fa20f45f94322cc49f2c20bd726337ec1b0c5778abf091e8686205fe0e0fb1480a34bf4bb31fc510281c7fe5f8c40e27cb09bc7fc61684fe604c780316a18acf40be49fe2896da800c1a8b3d5c814122fb075892cfc1ff436d112e9c2ff1c817cd17666fa30071ef8a171403e4b44ff4783f3664a007e988097f407c85d2c312be43a4ff1fec070c4ea4b2fea1634558188e2d8d0cc7fd0ffa89ab168f52f44398d6ac7fd168a717fc62120b80c5a312fca688e0553802170c75d76bfd5f11e89e5109d45a7fb08ebe3153fab083ff0fce619a697c0c31171563fe8f462320fe8fe223083211031445efc770320605ab13e44ff3699a18621d0183a6675bd47e2f9fcc47fed1d76f13)
(br 78
(k 9 18 0xcc041a61394be1f1318452ab1ae3c009bd0dae392f898b88e51478348d1f028515393fc1a051b27c051fc90ca4e54791e3bb68f9acd44b80a359c768443e8d57b55a24bc122c0217218156a23c0be74ec3260991e960f97c7e0200a880a1a4e0e0df63fe81a05138046a8e6b0887c35a7071da3d191a82ebe0d004d62b45a6d5825430f44a7fb2f8a29a1f29c34e40c6137896453788af3459c898271487d567e0157c3e3d25c983ba8062cc278a67c9ac1c46a88be0a3081836ac35838e8fc10c0a810107d2f1a033f02585b6c4147941c960345a145126a2cf4521441c07458174c9c07f8e46a273462c7c0887c1d1605670cc330feb8a2671a93e4e0e3a5a0fe45f1a8756a77452388a8d1f0d43f9a712cbe0692cce3c2ad0c0ea24b3b8b8be1707d1c136f25ba85f071666f77158ee2b0093bc8ff200dc828395c847539ca2c4d0c0c0046a8d25c3f9d50751459160a1d5160e431f25c74b40c89c223b84e013d45045574e0e0c8e8270c83a2c1429c65ca351383b880c01198267f91ea9cde72288193fdea89c0883f62c721d2dd763)
(k 9 18 0x234022890cb54e0f40286311048e4b2896bab16ab0317daa2e05fe130b75d2ea71165a975881c185dab8a69862972886a34964b8a45ecc310068d2ff959f9da6325875131698c032907f91f600ff5f80898b51ace17e4630c4640fe84898930718969a816c98fd8c37d94b983f156374e4537898b40c99c4c5affa2098ce01ba9e87301914ea2618914b42d676308a410c4720a264e0b5c662c31c85a1593b8c6439177f5f03fe1a8bce61d0f40e3543788278b1783d258c97fc3afe25dfc973f8bc3b060fb18968680a21afc7933abc671aa180239bfe51306a861783541e5132d12c4e05538ce29177fb305a0a44c7f9390300ceac6025a25f13538e6191ca9f5d7e2e16872093583113ab030e42219048bbfa6b080bfe2c0c960c52c3ff21d988aa90bfc4b4585f1f35089771e97d2d8cd93b80ca24e0e17d1d0a0528a9c2e77393380ff319149a5e260499c17c4d2e35698481893132cc342d971905c320b8628d258c89eb85a5984d0c0b4824ff13d76327cb884685dfecd260b50a3f6b9c99c4d2f1309c271ca357dca0df64ee517d8cd41c149b40ea7c50a2a7429c81f447e314325)))
(br 157
(k 9 18 0x23c6a01a2e8c110101d86192e4442d8f4b04b0daf6f00619a30507c0a4b5c88cde823792c5fd8c805343b8e44c6b48805164b2d498ef1e03fc4749944d66a17b78564d8d0b4ca8d4b1911c0a65008a20e459680f26ab00556de3903194034ff80fa623c020e0317a2cb428a3d1a5b260bcee32deea0151c6549b652d1a028185e031bedbc8c5595ae406072342267038fe19084712852474b0089862250092c45408e45ec63283fa320a17f5c6254684a1d039952c8c0500a4b038343f6236980ef24aea0bfc39188470fda4994944b9309496934d0305626290e43a4610945560a764a29123a5994020e5593fe1f3283f607460be824618baa4413256f3f07ca3008b46a314b3082d5697f60a07cb5d434ad1ac986f18a343f60ae8eb400a5838343e11ba8435687c965fd95828460388d2ddc2588d94621f2d34c028d25a68c80eb946822071f37e1846488b4bc258bcb44b661d446d16f28cf31a5cb5c5fd33e52eb4611c874340096a68020e2341a5a31518fb185fd048321fb0198d008a47a4a094d068143e2d031b)
(br 167
(k 7 14 0x1c14111c97c8c217508f4c0711884eed3c11520e192d044323f0449b6a22845864c890888d725f268491f089346da6621181c5a188b58572d36309a769c8a4e62e29c240a73a6a5c42771910f4c23073caad0c8d97d8dbc771085f07d33989a231a06c945a8d308be011186c2284584e64c0f8be62a7378f4ac2388c6c42ee323786d1a191735)
(br 159
(k 6 11 0x88193486370288e15829bcfc4dd311a4201698cf91c8a4ee0a18818f801af158bf2650fbc9466563)
(k 9 19 0x9607fb444a00cdf606b454e239329c9444012f8f44b46894a2a71eeb8468c11a252c6225094441fcd19f84f87223c726250749607068ed00a5c9d18a26525a051a5a360a6fc3e1d0f447518ac7dca1d4303fc1b8fa9cd647028767c6b1683e37c9267e2880fca36560276804050a4663eed2b1ae2f1f28891149bef0c3a319f4b09296c13b4461f251681a4b1fa9c2d258f88818482d6ca347c3693258010d88cd6934303fcac3911210fe088ac8e12395a8fc3f65f0ac75088d8b40303422362d00211d75fda849e8840345874cf90fcac0911ed00ca5bc2388c0a366f10bb8be391e87c963f0d8230e81d0ce5890e4461d1ba30061f02a39ac8a2311446721d210460a118d81fd48a08193a838f4ac7683dc84800a9c1c3a960be0917fa3d2c36461192c062bfcc2ed0f296b92090813a60e390e829a68b26038c2071b36b0475229f819af250363f03e360d2591c64ac24c427c675d2e310e85f01189dc561107e021bec452e7704a62563286de10a246992c72415f10918723e034c272751b105aced1e8023e2586c4222322087c2231032d0930103fc466b2f838b9a809ed12c7c095381fa8d1b148622880ff468f9083500a181fe365a58ab455994f22235699088614df829e55387c646a37944fc4203fc6ff1aae7b424008c8d8360d90b4ce40c499c91a3223ad5da1120406361235174d24d720c9dc6208c46fd2c4a06a753106206de26253f001d846a9605e39311428a043406225a0c87c86ad2589044130d868b51a93044375e0df568b00d27127a874604a0626088726503fc3feb91b4d63)))))

private theorem closed0_38 : ClosedState 0 238 (0x200000000000000010000001000408004000000000000000000000000001, 0x454514004411d5059444400000000000000000000000) :=
(br 164
(k 9 19 0x9d95a6710ca6a2ffab4520ff02ccb3e0a43e16722186253809e8d94e4b0683897d14928d2389bd48413a3a9c36996b7bc27fc78d91a010be6a1aa5f2834239d68c7c710be3300a389a08cf93581ff1c90dca274e163c804ed0085922362f9043e087d4aff71450611844e8c2c1fb3a86e9e4c13af87cb965310704d2f61b781c8f03f4028a6b1bd1c4b469bc512fdbc07a729cde8606697b22f0653e31038e69cde3881d057c4c178981c00b95aabf1889b78264306a0ba85fb0e516712e6944d342c17b7886970b05ede36a703b38b9266f1bc45d2a8d562e072109a5f6f1881c9c9f21803f46237fd28981b460683ff2e0046203f5cb4a277e4d218b8513a89e8c1c2d4c312fdbc8d146de5157f80fd26a34a203edbefc5c228e462a235c3ae513a7073156601d574e193a82edf46860bc5c28d183a983900838f816653786c21f287c620fa6469bc008385b4d9d8c710c4940fb00713072f5415287d1dce4a0dc4a4724b28e423929250dbcd64207fdc6611c49211d6a61bfd13794e0c8d482e207fc1f66f5f03feb515ffae9a260397c920ee8e9a85288c44d0c5f17e2c72310fe49a1fe4446fd70e55fe2ffd294c2c37a591c3e6b17ca2072987c2518a19ac2c9c6f09c3f6008e41befc28dfb5cde7fb1321859265112e9f28ca511c54a4a334d0687c43235341a1f699969c6c0c224623267094626f29d306c42020188d3792a4c96031b189383961ad5460721138f84ff5f23)
(br 148
closed0_36
(br 176
(k 9 19 0x378820505e856519815c7121780611178062f2593e5c60cb47f688de513880aee31a687a563fb28d8fc31c48fc5f070e83d1b2583fe3f09b29a82f1b4485a38afcffc66f0d26889ce4c1d0443a48c58d89608c751607089346e4c1d218064bd12da308617e92c4632791da79650e88cd4e64201d008fcbe7f10b7a1e981ce6268044423134a921795c84d1b119e4f4d59c2b41b724b2d0b40e1bd243414d61903fa6710c1c56910caf8ea3aa04c4ce231780c2d0b44693192449b09a8c144b410187eeb40c9681c060551868d8624b17c82ded103fa5fe300e8cfc0301fe326b1f86d349c01968c4e51a97c236a28c563203fa6f355f0891846352e59c2236219ae6a11ed1b2810d9681b1ffcb432ea378049f2301871d75f9681c635a3787e31430bf657c9c3519c6fd018d85c191af681fd398749d3424053780c192fd9c3d1b91744e6038deea3aa9f64539158c5d7c4c31eba5c86178c99c03732d0bfe5f9cc05168337e3d0389d7c4c193981c3fe8c4e61a80ea737ec94e2ebe263383fa01fecebed10685f37d804bc0e1ff2fca491a110c61a5f24de469868f4a24e18ccc12220e2f81f0cd302b940e271d1bc32630df64e8d34ce6795781c3d3546f2b3d18ce01049e4676c8749c1904e5e310965f45938d584b546028e86bf88ea93ba4437d8d90fea445ebe4e170be438b618965e32671bfe67ca45460b465229fd0488b880fe9787462234645a6b04b883235168191a9bfc5b4671430f45a733185efc21b3a341d178625f5107f4b42e797f1462dd738afc62c3034d0b)
closed0_37)))

private theorem closed0 : ClosedState 0 238 (0x200000000000000010000000000408004000000000000000000000000001, 0x11d5048000000000000000000000000000) :=
(br 168
(br 166
closed0_0
(br 108
closed0_1
(br 162
(k 9 26 0x16d96551554299dd4a80a1dc479e7e0282e0281a06078c8dc4cfdac9607f20643a38066e4b2b407ee7ac4c6e2b600a993f034301554290b864894b27c060fead912ab020467d29032599eaa06b3c8e4b0344c6ae207c0d872a126201fd491783f44eed5488c729900c3e51118e464c613a65c49f01c082883f52c3885d353206350944a34295098c39064ca39511ba46ed32f6062067b3183ca4720485dc533ee5a1ec7e6202496632a556f1df20f4f02e4b1332c18e0d690c4b2188822b1a9932a804c9c88435c938dfaed318882263a92d05c9e27a180c27049ecb4aa1fd02e17bda4cb401899acfd1a522a264cfb030b67e00c5b051b8fe45b408251acfbcf2a89d28b6d5012d65bb1186193f08c24238dc9e06faa107a7e230c824090bbea85ac425b0b60a371f84d031182903118bfc3cbff9e3993c4f9073870e9100c234f0f08c3e0f1509f223448321e873105107ea14461f1a9f44d6cb43996896b648908558c2697c0c157f6b9c43e93cc61e5ade05a32123591cfc6b3c82a6b029888407d350e1207f968183f133e8845ade1cf3d3c4716ada199856a5918ad4b051f4018987fe8d17fcfc3f150fccc118152c6a12621320a7d5b0480905119f4062133cf2b)
(br 154
(k 9 17 0x142e2d7b0194281c933c1a0fd87c5ab60398c4ef71485a1764bd82e6715b911ac91714452953d9682e7b168aa689b073389c8610237eba83b3dec248a91627339964cf65a0b8b56c4405e840bd0bdc0f9264a5a342af60f770073190aa452270481f138446c5b4b8a41e4cb6940b56e4d663f02b262de3305f54ba605c0ae32599efa0e2e4ee4d93c9182b67d38a1bc8ce52ac4f22e10c9cf22916b8a542952a84ca8b16cb74c9500d7205268b74c157752b18a1e521ab4173387f42f07f4cea5a9c96f102090d8ba55a607f45fcf21b6c471b812077b8bfcd34b030b8886ecf0cf28be98c0c2e1b00d2c462212c0d356c01c7fe3659589ec546eb2c0659a58e41da74a0f83492b30c2065f96792ed3a539cb22fc9a74a2fd1f49aa5295967d268d87969899e6326b4d4a37498936367868a2e74b182b61ff90c5ff12c1e92cf7d2b)
(br 160
(k 9 19 0x1cf2479fc9e17e8ac363fbb8785c4ba19d8670fa10074b01a481a7e00f3e2f0f4aa8e039d4324fa69b8beb9569345f81c351292334b0904b172a81c24ce36fa62104d61b29054be2208848260ee623b077d2aa852c3183b3c3d873fa54b33e1ad223b07184963b15509abd817131183c362709d8c4319909067d04c1e219ccb20399c2edfb2f4903ccc59cf410256a891081c2f03a78fa832cd089227a844ce39eaa4fa446a0fe8961550978126211e470d1509652120b8da852a18b3ccc4c3e86629cf09178843c950bc6e1e15218cd3c390a885953449189957606306927b1fc8bf2304672e297f02731109940c213543085820860ca231495903fff33d8c6cc2ccf83137032fc2e7d2ca585fa591ca22a597b1383d28a4ac465289880749bb1b130f401ba92472520c9120d071504651316799922151987d148bd259ea2651b0f112a407e80ca40e0489cc22fec729f339981e8c85c0e7521bee08b20f213d88807311d97f27b50aac396867892872d118885e9a6781cb8ac03958241911045733e088e4126a158cd2c028e4122dcf1b818460367bb8a2cf0480c569a6200a1a18a58c83129033dacad8072dcb80d43c4913e5541c9b2e39279fc1e83c3964b456a1c9)
(br 118
(k 9 25 0x303842b5933d8230fe32351d846231267931fc0188dfcd377aec1ff2cafd846b8c9ceb44c0ffb041cc4369899c3f8d4a116222a035162a0728bd817e99c5463260f00280c1a3617e884ce25c4c98d731338510d01c480de70be40b8a26048843c542e43836458685f67c87d8a96220fc604ded1f9e0dafc4627134c60c42406891091c76c9cb8c99c5403fc841da74a034be6301888108c80c454a52b19a82e7b731ece4a56185c9e34b4d303d115ca95220ed32c968af24090bc54a50aa89a67a370f38f44f18dd0ec9b305f91398f46ec12d17fcf7260f67d0819c5b267b132383c554a044555aa107b3cf72e71043266723e980990c6e4cc592de719b47e67699bc863b509988d109ecb4316484b4c672a5c9041797e45ec4218e985a48923720e12d66b93169ca9bc07439ecdf922e4c43c24d3a1012d3072b087218687c24211d85f3c1897fdbc31d3337d)
(br 178
(k 9 17 0x48865c30c984c5b23c9e1f909b3e6d44977793c4f0701d9c3d061528b1bfc24722ea10a55fd8110bc9908092dcb85d6352a22a93cf41f25ba4f84e5239e48e4097932676d4889dc1dec7b1e85b81528a4f72ede098ed218e5dea218e2cb62f449e96e99121b06f3c9300c1ff3f9841117afe73efc0686f3c0280f3f756c39f3c352603fd2c352a98496b9528355b0492d1b5207f968095f35be8063a96cc622393d0716cee7d2a86a7d2a83e46d291f2b903954b40ff9540fd37fd485a3e94a5a065573102408c9680254a5bce1aa7032aa680e5b3d9128b0640e96038df19ee98beeb0c98c86de6252bac050681f3c7a07cb61b6983be9588901ab2a91a934e4ea5a1d82230d3464b42e0701fb522b7d30dfc2a44d5287969ca79520cac8ad9c448ecb456a12109ac501fca6be86c07faa5fc644d6331d31863fe9e8fa1e972c885bc108366f130c73c9e5a7d064123918a6806172b4333)
(br 134
(k 8 16 0x35b11cc08838a40a373f498f22906d7f628935eac61a05c5e090506ff19e7bb44e634735063075173a152cc4760187b82071980303a4878497fe34d8760f22cda2769a581a0385d243d0198c0fa71201d2c23c10277f6bd69541ff8dfa0fc64203cc6e63517a79960bd2e323f93d6ac4aa27afd9c768dfe3211658380e0f41ceb4e0300731538c82886762198cea0327491b52c98a82e3b018f5258dc1ce61362fa18199e993e511a92c241e2734c09089985c4e3662fac9)
closed0_2))))))))
(br 166
(br 162
closed0_3
(br 156
closed0_4
(br 108
closed0_5
(br 174
closed0_6
closed0_7))))
(br 108
(br 160
closed0_8
(br 156
(br 170
(k 9 17 0x2064c32ee8051cc081e4c945a0d902a9008399cca2685c108990c1c12fa3287a01528394a725a1e1088c26a04343c0dc8412c23641c72810d0505e2107ecee010d1f0e49a47c583f677618185e2504f5453096f294ee812687c4d3cb640c37f80e12210d0227737ca04724d6c82f0d0e58401030b1359d0c6c0fb38de5e0f8de191ea06af0c1684cc2030b0b416a6931160fb29e1eabf9860117916c300b5cfc2f458fdbe745437eaa55a26ab43ece0ae1b64053e8547d0f05764721619c1fd1c9cc1487191154a73d94fc8024d2983c11c30349a0ac98b62ccafe268649cb71a6c80e47c9942f959a1774de05f2850f00106d9986dbe60a37fc9fd61378a82fb0021afa07a482e094d5300a6fc315a37f8289c3e3d671d602451185f20e01fd070537a2c264cac77228fa3f054fa3ff7924cfab62d99)
(br 158
(k 8 15 0x1fc420b08e0905899fcdf61344c3a7205d9803a7fc161ff4b89efe9d0e8784f09d882d663f114160589816fed63b027875bfafed60e81cec4fd4e87bc99ead599bc2fb2040a1f0385f7ba43a5d1e490d8374122a751fba1e5a01f1d0beecc7613dd13fcde23f410f3aceb476dd2593026e71d9bc94598742c9fbbaa0f202d71e5ae21168e9cf94136788b0ff84c39fc210e8b5354c00c685f023909ab2d74ba77b48fc8ede4251c9d512371d5f45a9e469d49e7e108723b1cc73b29e558dfe192cc68423f2c9f4764c0ea049ed97f1bcb)
closed0_9))
(br 154
closed0_10
(br 158
closed0_11
(br 170
closed0_12
(br 142
closed0_13
(br 162
closed0_14
(br 96
(k 9 19 0x9f0b3f88596088a41ca2c3452930b0346822de10839d51785994b2021b80c8f089bc241e211b0a45e8d008123618905662f3286c762202c3606729a028e422029043a5f08b78231ace03e1a614680c0a0fa359c2d8c0080262164787c1b316704874d46505c4c1fcb5c07720498c011b8a4148218818590203188422e29b52340617f834d7518488625cc9f02144828ec2e1a1b20c02f2a042d0cb202029c80a1d8d0be13f463ae650b23e4226d854431a9f1062fb093e392ca3e414ca02324497d02390be0fb4bb6c0a19010c5f4428d63075359c8748a01051783a820291c0d0ec78327511988d61e12499066be3212341e2f3e9146223808f812119043e02366a18482650b0e8843e7d0d8610ec180a1f312282a1e6a8d6707234048e4648d671a8a86e0d04d4dcc190bc2e8b0d4194c1f8d408086e17468780b8198d641717eba349f194ce31031aa34156d964065c310f80c837e178c441988bccafea61646b6c32809ccb21a0051631050dd04310d179942c9f27e41ff2c86e31031a84c49168d0345c1be799516670b81126cbafca43114a24a6170d20c0d07df94dbc6a12148170335a8c1b16650bb50050ffd864d8a189173c07c94c3c1502e5e390d07d98d83536c0fb0106a0a06a085ac86c1e9432808742f188622f6fe8742d6a6c8eca6d737f4216f110b21a0f14c2f265f9b6fe150b10446450b816536b4a1042c0d084741e45189a81f2392e1d27eac8c42a0543e1a0f2101070a6bf3780c2f118bfc55b6034541c4101806011787fc4612367d27)
(br 148
closed0_15
(br 100
(k 7 16 0x3a00c191ab29dc5e021d1185c0d8b81446720285dcc034090444328c97c9ac30184423019f8322506b44064d1b2706c5f230a4565f050bb395a088224171a69161d019054efc191cc5c530688eb8022f2b0915)
(br 94
(k 9 25 0xf143826b5448fb541a3c44ec4b11f84d8a920e4682e188de3566260dcd60e7f2191a6a73050621af109ba80e1f02807188bcdaea854093407170641472730adaa1d18b1868ef0702c6d89123fe89427c1f22625f106883e44fc4e67f21f281f9038680e7f2cd897e1b86d62326b4d0315082722b1d42e1e4860e4fb0103e77070b9ae341357bc41ab47c48b0291f2b1448ec7c1c0e0c0ff463196c50679994b517eec5061fff10021117eec4da2601b126b218ff762e331076ebe843013985e8b0e86b941339f88870683ffb63523c8631eca1c441d4c0d7b663010c8e41c0385c64221c8682e398d41404370161a1147ca040c1b04c378c0300c5fab31dc220334ac91637348984702a4857a3e20b8d4732b269d4061a3fd12566e317d8a8ca03fcb281190bcca220285ce4b93cb9835016e87219778a94cef590883d88469f4a7b60e6301807788bc54c626b2d64648b67b64154746888e4788ab9c19082198cb25305011640539779f4221bbbc6b053e9d4820e4df61d2101482750a8d80838134380b480e851707c0ff8c8f51a7d076fa310ab2ce4d43e8fa42f2dd002f2365303671ae0ffad502178b869ae05409cc0c2b019a8317883fecfd15b6ca60102b47868a8c4d4db1ab5c22410d54c0c159a803110584cc5f41c2410c2c151b2d5027e0e02be20ec61dcd62a691e8c80b07fe2766b36c623943070c9fdf4028c8322104854211f824b2310d0701da4028a9a46c046d804b2f2548acc4320ac590731868a81f074394c2e73693505634792c8047a1ea982457c9dc9a29014fc426b1341a651b150327)
closed0_16)))))))))))
(br 156
(br 154
(k 9 19 0x385e9b1f9085e8d1bec2e076382e079709d8e67508d81ec7689f94a2f4b90c9a122a5b1253a3b1e56c204bcfc8d0e8bcca4a5bcb50827fa5c4dc74912e4e57b198e7e23078499d1ca6cbf2651df1a844a2ade0347924b2dbc76b60691446030a50e97e56ccfa11db78c7a529cde9b599259c6f55925664e4a2696d2c6c2445e179b5a8fc36cd894b34a9d156e81f613261785d9e17e42ecf8d0ee04ca17e476121d8e806cfa17d072730e9948412a1f701f1cb658627118c8cb8e0f83cde940506a2c1f37451144d3a9388c1be43fe3b63530741e850f82e1d2752a050426a0404a6652cca6cf32d280a5101934532298e347a25e949a725c8eb3808ebced1461cbd28a5298390d9ea1932709a03971703e17258f3b312e89d80e01c3b221767930e401d1472c2033785d9c8c7ff411b0dc3e5c83fa23b50dccafa136d47a29beb3872011b0421b1189c5e94244080b0c2e17e423655284ce90217285873a07274931d94d8c1d2709ca6458e65c5c43074114d8f4ab65a1d88a28584ca3b792053e6700e1d10a7f435eee50f25f933e5358c0d328129a4e408bcde408673c121d7b9ea98947181f67713e4fcb6250b2433b7b8544b5e1fef14e2fc934fa8a6f25860e7ad9f4ec3b8df3c2e0df9e9aa702a08b6190b8c30140a092c7aa7421f11a9a0fd9dc229fec1fb20be8941907ec414691aa6cf421f75937b)
(br 160
closed0_17
(br 170
closed0_18
(br 112
closed0_19
(br 162
(k 9 19 0x2f0b81115b3e5242fa54b0bd228aa12541e33e54c10799fe350548a2a84454b059eea1cf226c59513e4ca04a049e1d1bfd868712a79cf00ad4229106a2a4c3df42c81ac45e358294a37f8bc8a261d1513d523584f3c13034149e3a8b32828554924f8bc3034c6052f0e8aa99bab60e8249ecf2482e25b8d24552656161bfc5e178059e1d02a55190ffd2cb6920880416ca0aac54a164bc020a24d24738aa94a60f4b090423707914578cb67daf26cfa49ad914ac2090b3c7e65be8cb5582496260f3ec9cab781d4685f200422721d46eac399e0932a1c3f2a2864cca3f9948e4f508f89e4632a84927dc5dd00219e54fa1d220fb012812293c9a9127e80927ca994048e93c7c1b848648f766c54808442e03ecfa4f00612d76595075122119fe2765dd0df207d922428d279f46510b5cff2a0b80774e43c2687f741c8064c5e07fea65447048e50eaf254af0b08d1d9fe323648e919508857a1c8e7fd67f8cc08320cee8e52a1394b5e95119d6a54a9ca0fb0f09175903e3a81768469e469db02205fd6d4211a7eee58191708924a9592440b27a26940d48a49bcbc0b238e8a86fb11aa455278554213d9743aacf13a1cbc04c38461ecb394549e3a04402192105b28ca010051415513544e65911770e4f1dc3532d)
(br 100
closed0_20
(br 96
(br 102
(k 8 15 0x5f0ea53074d16dd0723b178740fbafcb0390108869441feacd428b2565cb94208d787fb01eba442f1cc3a9e52eb9262fc90efead035271239806bf4ceb032d3339deba377494855a8e6ad4147b5c27979b6720ce587661dd4d04f04f185a989e2f4588cbea848eac99f486252982c08944a7962505a482228815a64a5387048c9e582ebe941c307542c1dea8bf21d13c13ba9ad7035364f03a98a6298393c4412ed53b2fca85af824b9e4b8112699f21bec4625b9af0765cec211c902230e1b8052201fa220700a0d2ab46714bda67074b86fb1907d82703ecfe6fb5680e3e4ddd00400d2845ba3b070e4230396144023b390c874a9816359)
(br 152
(k 9 17 0x265506ff02d48e45eb97f5782f1570542afd06ffa95cbfabc092880605e72842aabaf762785e0be45f6c113cf5172a3bcb0050751726031eac524404542c0371c488a7546b3d0877f8e81b960b3bd709391028ec6cd149c483d6284c64d6911d89e2f0bed2639b30b18c3e0133acc8f5984c03191b24d66e368c4e58166b0f62401eb8094eedfd0faa68b8c41893e996428a90412068d9a29b0285f241896098262dda85f75c3907fc7d56b049a1f598f5966eb19505a1d949124c54160492312476517e41108433267d0262219652a8aa5f9cb1768a67cee8ce4f07fe1a22ac10d1b8f44cfa0b65af082054499ca668b0482faca0a238c8bdb767d932a85f336760bd708c15059da1a1c1c59a2caa2ab101a363fd80c1d0f89e478d87d9d12ffaa4311e07ec35c7aa1d60fd86eab8caae7933b23d0ab32a92c22c14598a3906c42020bfaf149aa504068b89d509f37ea0815663d5483c3805f360ac5164b9525)
(br 178
(k 9 19 0xf472b50e8721dd513c6ff1788d01d5250740c86a34041c898ec5c088dfa03362944e2104844433b0106502c50be4763a08944aa7a4a0e13c3a1283e79f4c20c88a3d8b08a0faacf1cc0aad0ba780e6ff01c9e5f3603baa160edad0cb80700b1422e70be476a5af01dd50b006d43236c1c4e09315f59f372edfd01db527e08123d0c838190273e6e5c1137f55a08a78362101c6ff0eda8492ca804a3445aa012d60e0546dae08028d1525f95d86c4e089e8380eb1952550b28075fc9f41c874351b2654a4d3c4e1b0449a0082ebfb0d03f48ba524c078f0ba56e436121e2d41c721101d4216029441e970b849762ec1c7c4a5c82e04bcb92708c1c80c9846761ad2e0e952f07376323a07f4021d83812220e81c9e0907e82202c4d360f2786c760ebfb0ca164f0881d1c4e7a0fb26c1e0bc64768d328763a072127837ec493dac193f8ec2cd10985fde893f3c0e01e4c323e80e4352230f01ce607f42e2f37fb5e5c254c511c8738635002d6270c8f6d41791c2d1362006bd2a1bfc25de00ac45f5b020f50b0d228888e398452a121ff1120ffac4244e1e259440707eae4e76a2e01fa4747c96b72108e53474768df20e03864728e37e89c6185cdfa1ca38480e4b0f9bfe6501024029be4120f07b900e950b5c88c8f91c872323a0fb59)
(br 174
(k 9 22 0xbc1f288e49a1291224068788c3904a947c840411268044ded4f8c822350c91f20885826a421b5c2c42e576822498b14a165486427fecd1e163e5f2e1e87ab900444a2bfb034390aaa8723d4189073220d04aa4459d92b523e396cc155506952011c834a21e08aa46e3f262306fd6e9c9d58c091b914765e245546419319a908760908a942a1d914f40c846bd52a56bb19b259b44ec7c678becf30bec268b0f5128bd11512a48518f6cca858389a07e88c1e8b0e42235070e51ea514444af11c493e19b503d34240d295450a161c85e390caa4558c5ca5049160709391f5024ecdf602655bb5248b64aa213902425c98bc1f61501e12829ffed25423a44e402450a859e91e73238e4ad1c8ed52a50b638139476841ed3940f2ca8bc31b955a164511808b961916540d23808f8391f1e8393f98f740fae47c8c82104ee8e42a9a3a294e403f7b572c30c92222510e4d41c1befb41e6cca866041a83a040708a55026fb0320e7fd1197892c165254023b965c9354a157054a61210ec851c81c2f3d17fac6c2010b448823b1a85c7aed0490c3ab907d80e9d804ffae4d1340207b9dd1340c070dfa67c80dba1d37ca55b219cb670aa6fd35d4b2247118a5d76191ce60201f6a50729402416fe83e4d1ded075ba4326b5c6b8e8ec2d9c010382a3927fc2d4b52171940575c25024ffaa8747f4d1927)
closed0_21))))
closed0_22)))))))
(br 162
(br 160
(k 9 21 0xaca41e41be8534212ca44f50878a8513e9dc3f3c4b199ac09158d6473f678cdf536620ac720fca8cb2160cdf439094d98a861c048adf5364e106537d0b14d46960784f95083c2c2a652487e4088054ea31adf43300da8a42c18e0f918a0c4ca67d0b4b1f5466f56084d40b0f0660fe89a861c3105a8c7c508592c1e4f290508e0f1885bb83e8542cc442a32701652495b0320c2b0488e2901a35096c1f92c4c2fb2d989188e230183c3b80c1e22165b17ca27701a3c545b0e854534b3102a3a0192ca49e27056304f425dd5817096fa0b17f854251262a3550e4315a86b04808e42c9e07e41602ff6b0b208dd6c7998aec2a9b0b61fd04904a36a0a4f0350a054b03290c41fb6d94c3a188a93801af3993e5f072125faf0e4cd643301424c45f049383158bb40422335301fa5a844c4efbb3881c387214824c41883f43137590a8f9623313d4233148824b6fdb3d251e27014c404a4a1c092732a854c03f42e0a33138a40c3c478a4b682084b7d68f149b89ca91396c031f4b2300aa9151380629111083c154f6312d9e0317806c718848a3093902406a9110145ecf2a4b52918848090e420bc05427354b3d3c2aaa01fab5292988c060748cc642508c65271688dd6e64b40d45a2a39054626b1c9dc9a52006bca6a30165197f3c4d64627d8702462c73ea849c5c188b85449c751862e218ee94c270aac85342aa6d8ca319f3f92cfa3563047291718c021f2d997b)
(br 154
(k 8 15 0x3119f83f8353092a53f9312546cf0ca2a5b5333d465b14a4c120a5187fc8ab95622f2114c24be46de1de0666fa2d8cc3ff1f9f4ca0ff694c4435792c4e1f2985e14a1435ca1bec5e2906c987d8c4689a027d8b00dcf219489c144d46834428e2ef60e9944da5008460b8cc6419328254c1732d48661fd03acf1c88c0a6665010a31f8b67accbe22424885d26144479ea37399b456c60d7a4cb6333298936fa388a43e6f1f51c0ea586f917218721d0062c1d472709692c61faf7b2d)
(br 112
closed0_23
closed0_24)))
(br 160
(br 174
closed0_25
(br 102
(k 9 21 0x7607014463b1693416d30e43a0e8d452c61687a091107147720a1a0464daf494f3e84d00b3cb40c05ac4e25b0e4a0055f6190e8bcc6678049e2f04b9e2faf06ae29f9110249e07531f4168093c7e7daf13e4ce5c056888cc27d1c4010700cfa298a546039e1d6999e1d0470d49589c47f2add12d13e6641980c1c46d202e1c0b25004b49a03fd0e148cdc47f2018d4672e14d69884a990d27687070641431a4b4d32691899e2d7d9f0b4c205349a8d38ef6269a60a0913c4d0c81fecf2d158194c00934721d2d048024d6d94c0e5c248940a1214ed8094d8140cee721d199884a3101806010c5dce45f3080c9f3e144ccadb64b232e49e1108d9e032b05607f948fa666200ca49e534d0cc9e19a984f11390e89e5d8dfc9f1a92c9e6707fa7d13e47617c457277633484f91dbd98e620e51b3cc220f3c4a624b2301c2903e78940de41994d8c14b4d8d86b929a64b469030524f633450e5a03cf25c4a3323a1)
(br 138
(k 9 21 0x2e631522f1702a78c610bb9352c4d034962e2603ee4ee06550c7b1014bc3a4a1041e4f0941f90331c1e0a8610a614bc1babac3b818bfc018349fe36aa1552c9e26028d22ff92cc297173193cbc3a2a161489c6321c7a97530b063830a85c48c6b92294c6c4f2ed8e4f29a674c1929c8ea87a4f0489c4b8a8250e27170540fd758d42609a5e287a87318241e4f0252c3d15890910d2798c540d2285c948f229dfa530f34c1296365e5a218464f6903c464b132b4ee060992cda1d018589e0909894308a93c6c09891481204c486c4edfb04f9513b1a6412150c8e96a48065534ac42625638aa5e1d25d32d302d4c321b9228f448dde61ed32f2d7d16209a1a8c54120529a1da617fc353fc8860914a5c36991700c64431ebb8360f05253306d125369b040dc8a4b332116a2401a69146c4e4a128365ad331d2ee614b4c9ca6162383c2a3a85d34269841a36892d03c5a160482f1ca69202c94496082cb4a6d37d6507a06484f332069f0649a2309094d407e81f2f8aa4d0d81f59f44901a0c83330f090fa133202cbd1e3b3527c1e970752a127312a796e785a49059dd5a53086ea77028652d02b18163b1715024da3512e5a0902746c16e8edb464a7760a84c927d51aa814cb84c252a274fe78aa9bd30b47d1a8b82d1bf5463a0b52ca4fa35630a9549424829f42e2d997b)
closed0_26)))
(br 174
(br 154
(k 9 17 0x1b8966f0fb89092a8526f2018eb9e118a62c7101cdc84b4951fe586a131e58030738a3401d199d4ba2410649a0c89d9c5103c0c9622425489622a52685cce1214645529be51a77270b99e4c1fa182e7790d7b784637d80c2e6700c0ecb3390968a8de0107ff6f2d01b2c8b8503a1fb2308e060d00492086024b1dc1d7874b47ccc93047261fe8381f6bf01c938b81d9667715f87f25aef071258e37ea52ff8e3ba1fc9699ad82ff8c25a125f98dde074989f2b603f4230b8899c0e3f151847e2533310cc759952641198b8273c072281634257196d2c634294643ec5e1937f8ea378ba0938090245c324e0941c2ec60542a7f43411468336f02466138097225139c5275f9e2e9a03894955fb1a8f94375392cf475498330543008f8c17107696170c8049a40864259d864344b4d630cc33190099cf5ca0321a01c10321d49a31faf2d7b)
(br 112
closed0_27
(br 102
(k 9 18 0xbfe05915730e6f03e0de312802aceac2c5a81a0ff1a82897b28f08da24a5f0704e2917019ca0fc87da405e09ac4b5e349180fd3ac2fb0b070275f128ba6e79d633c1f655e9103ffaf348ac1f933c0dbc0fda3c944726f26781d5e08cda9b050f9821fea140c7e306bc1c94c694118346b9e14a8f058287f3dfc86710392ccc318692cce0c85c42630b03f65f18dcccfaeb900481004a28127ea0889b6390b82ea29a0ec21c13f8c872c651b383933e58dcc7c71350f42e2095229c30763c3d4b09a8e32c6519c42e2e40125a68014702a444a8746c64fd6f0c5da73038dc420b9cc0393f65f23199c4e7347010dd2202989da0e96135b65ff9f1a85214a4d164b2893f4010cce24fd636f013263714823da6700fd2f8899c6ee20b86e2927edf818020081f6c04819bd9c38a057e6704e79a83ee94b43899c025a0dd7c1baf80818ac2d00c941c0d423660e5f15918cc879607ec224d03805a3dd08cdf9607ecc42d71b1)
(br 147
closed0_28
closed0_29))))
(br 112
closed0_30
(br 138
(br 178
(k 9 21 0x8a25185f42a58c9c120d93c632188d0f8e607f8651d8c94b4d23a058b41dc2ce64a690ffd2516aa9346447c81f6dd0df2771489ce6059bc42892787e4958c460bfe03fdaee616a65e1544a5e1d019c68d4590c47cae5de4a5a06c0b0d898b4bdbc7f231824d2728a419690497b8837808027f1a8c8750c059545e32c6008dfa47c98cee09268185f4369670ce09550c83d251b2796c2686cb64a5f3622d0a0d28818bcaa31c94143ada65d30bd767905e4ba6388632a864de69671ccbf4cbfecf0b6050683e0d462883c41a8954550f2f03202cfc61441a2e033383de5a6a62e49fabb128b9d317b3d9d8613f576db128a9191397a88a63ad1306252f33b98023989cbda605c592ece8a0249ca629b9864ce1e5b4a0a6712d6e9945314d95f46401db699a66a6e81f0126879142d36c6cf422ae50d524dd36733)
closed0_31)
(br 102
closed0_32
(br 144
(br 154
(k 9 19 0x14aa60288e6c2356b8cf242d302e4b469bc0627e4866f31c0ebc3b790968d491d8c80319468f83e4b01b1c8c8419038444652e380a32ab5bd9da6364a234643903294ca248962c3cb3459d48c468e48c1e658508406911eb4c19070f4e4411d03d6a11885262c6cb431aa446050e8d846753f1e81487ec5fe0bfa646033d0fc9ea8d5881c018b814031f428861919c1fd0ce89e4724642104de03a1acd8e46034966f1b41d7e9928190719a34060e8e48cb68c37d8640e22d5622070300337889dd1cce0d17a3432ea03864062f230a4761d1ca2c4112eb48cea3197f6193b81e2dad0bc7c14ad0717252230e5dc0e06360e406ab290eb4c053449f924a580fd88818380a5e007462fda98461f96f3f2700c3e328788c2304e6511072985c3a1eb384e2911c58d50732806c78bd11943ed4112098e2e16ae429398b821a3234b07c2d039ad4e051bda88c1e2583cfc0c94569182e272b4a61723294148b3281da80fe43f74651a0a94fdbca532b4c676384516920f14c8603138448b2d6f08c0a41529bc2e032505d346c2407fc7fe22c0c2e670e81d8e0ffdbcb401869bc9468dd9160fc8a5bc2d61a328c76a705f961528ec3ff05cf30ffdb4eb46496f1046e168285c341496a8d4e173b94646066981ca5633c80e497a9dc2f46963602e6111a9ac43fe7e1785c2d0388c4d0f8340e2fd0b888ea051788c2e670f80d041c9b43f6632582708a583ac68c02b792dceb101849654596d2cdc981ff03cb4966f0c20ff8ffe944a24b8c8d0ffc3fe6f2185a1e363f31)
(br 170
closed0_33
(br 142
(k 9 20 0x8b17a7cf2078de54a2c0123a06ac4d5a4a4d80252d789c9849808985b484d5d9dc4d3bc590c4c76e61daa2a734889ac4d732fb38d61107f4be6a1cc4ca593078ec0b49822769721929fc49cb9fc6f49a985f1d9286d262e49a1984e3499841e3b6d67043d35284412730b295a63b2510c0b13938b051751e85a6c9325079bc1d805cc369138e19caa82234dbc1788b89a54a39672ad4a390e9a82e35349d83a8891f2775281fece390ce02354fb4a49181a804766f5512a9586176701fd4590c3c3e2185d9c3ae630d54e41457b5cea0226944136fdb29fa7259d4bf512f204027528c599c44854599dcc6a1221b25499d90cc21440222738b1d4be3d670a925498047716726f0164b3788d8b255fa5550ced301468746f29f64765f8447f91db39c83a6a4639b0cbe9f4687502352448b12aa8ed01a56b9c8bc158c57c8e61111d2a4c0ba24ef1a1676a046c6301fab901268dfe16ae20d52b9c9447d90488c595ed323e40f05b4dcc35d2692a52530c43b20911119dc2bd243c46d31e87f4e40c2184afc3d17b4ce43a07cbc118f54f4c72ce3643eb91be42f26a048107fea62c446b8990c45888bda63d890de2236721c8eb194a3b698167f9218bf0e58c3f4a491dc5875cc0fe844ce17352d)
(br 106
closed0_34
(br 98
(k 9 19 0x1341fad33b8092c13b4c345f03fd3f0d25ba8387ec12f81c96460324daf090399c5c072acf5a903808091285fa01fb5e4141a5839fe3c0bd18fc8201a1ee30ffd460362ea3980e7f399db460f01050b002a185b2c5301192588b167aa834b114087472c660b382183f42d1221731fc32da80e36024e0580204f2e1a8f258581a4b8983718021ccb80fc7664f92d0ac1f0f269cc1d496013f070d88c9cefd312c3607c3496650383a1f32876f9a18da2426bcb47310cb42d25804640a2a434288692c64bed30a4ead2028c60f00a193838290d9dfe0f19014bfd63134be0717011b1751681404e44b029464b071d0b9f12ca701a4b750f0d83896466099c5c675a8966b3a838c6209c99c5c0f050b38d061d58c37aa1f2047a3a1cc2c3604809c91271a5835940fd8342105c1b8c010e81eccca4f92d351d40bfe0c1b1082efc0e1cc7216650d89c210dacc043d399aa180bf31781443e21780466076a9949f25ac25a82cea32968420ae702ecc7e079247eb31ce3fe35987e0f24acd1fafe2bec2987ec9a1f5981c6c5308c4cd8210db4c1d56408e82e8d2c9b768247e0b02fd6aa887fec125832b33181c6d6a2491497125a2482b8913b066c1459d890c1e1ffa0c51269cc247e2e1a6082dd69fc80d09390bfc412880d8f0b608ffc4b828b49aa71f8be4d3f9af1807055382f0779a4b066d864c49084163f27f84b26a318c364599c5232353981fb2f9c8b9a64bb38ca6a0c9dc9cbe212303cbe0782cbfc6074560da4d36861f9a303629a30d056f)
(br 94
closed0_35
closed0_38))))))
(k 9 21 0x141d109f4bfe3118c52670831b82949881c2cb30fc8fade18a7c3ab96da0452298c58c9e0c8bc3a0a42cc596c2257f0740e1476c3a9927119cc1d4c805e673630745ff0381d2f8bf412dec17d01c828b07f21d4581c962468815164a1746009a252810453d39e882c7f201a6151d11464d327d0701a55d112912060cb6cce0206896662c0f86d167dd11d3b0d4010913803fc242f9f3d064741d1f1544e024a228015f4f8443a724f81fe19088498872038dfa1d19c040ff250045211316303a292506fb07aafd358357c2c3a2544844c41101a7b9c381a6f19cef91ff41fe038a45e6f37e87c3d0a20ff1e86ca4c532e20e804e608c0bb61c9b6227321c64940300a14e6008e47c3fccbbe842108ec39872507c260c94e5df42414b194c399bc18953c9fa10914488f4448a4a1b07d986db1346e516d8340c1107e86e7309a781a8709e287fa3185f72e160e80c9a01fa9ad3399d80fd8701fa0c83ec6d88864e6d33b0e9bc947f21ea449a1bc676994cf48aafb488162d9ee20c97f20b4493fed3105240eb3f9ca2a33b279bcbfe0f81f61c1a0405221c8762501db3383a106164fd4b80a7c641c22f174c220e49adb0b048120a1b0af0d0b1f43263d37f6106dc40f8e4be4d088081fa089c40fd5c84823a70e620ffe1912908a5a618c3ed321a3186011ff44631ae47c8462d339a7ebe64cc1e65))))))))))))

private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000000010000408004000000010400000000000000001, 0x100000000011d5048000000000000000000000000000) :=
(br 86
(k 1 1 0x25)
(br 138
(k 7 15 0x21d2207d8370b12a2564719d346641e6480dce0b65cd40b0c82fb85b278b60fb2d07a6c1f99324d2e0f7925edc4fcd5885e9b05a5e48b680a3436878949f60326d26c211a0499614680cdc128bed329b05df)
(br 78
(k 6 12 0x5b16c9fec5608ae973485955d21051fde5d5a8210d228dc05239147c2c14915c4454aa6ce237594cce83ff9751e495938a456dd25a1221625792ad6c5ae90c337019ddf)
(k 9 21 0x2fe8342e2b2127e821590343c576e0f80cca01a650261329b904c509904ca378901f32640b9cca231ac1ea9270bfae7f704e4e88291752602b27123d26050d40a6b891187842008a4ffe6e2e885d68a1c57e92930072666742fe814c24a8045d472088cffe4e8360fb79301f24984c2fd208ac027ff892fd3a0115a4a79629302a5cd201f65acd7b9a43c6aabed628a499264502a7b46ac2d5bb466416dbb25a2b12be900f90d93f41c5fde50e10ac8b5d3ee4a2283c4ada13a6dc52aa3c6b0d1a80d9d36c4849882c93cc22b12b6f48064f12ba4b4252c86c9e07c8b72416e4cd88901469ba17c9278d408cbfa9938969b80fe91bd58c6777c9973ba5ee23d265a8237436df4583e4e26911c361a23801bcba4bfbbe0d27fb0494932e8ffe41068948f560d9ffe2949c8914254988b479b4bfa81df22988c1018386419011f1badf010afd2fa440e622ff99c0207dac82d2fe512e9319d1c664dd74897245f7909427c8a75c4f259f7006353139db889118d62339c798831118a4d70e590116e0f32008b504070b8a4828b3e248e71e0fca455645b5055b1be52350fa4c6f9b4069379690bfa1f310a52e1b0e33a493081a499c85feb20a05cae91590d8c4d4eb24a4cacb41b86c8a5a21d641f92790c5922b0785f615e09e5260a2adeeb269078c4ee6a26002311484d65d6452d6e83c590ff4488a402b25bb6770d8aac907bcac4930defc08148ac9fa2ffacb240f8a56593b61b650b))))

private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000000000000408004000000010400000000000000001, 0x100000100011d5048000000000000000000000000000) :=
(br 108
(br 156
(k 8 16 0x32d93490207ec9c77c197b928ba1b3e96edc37c9cd86f7329c424038d3745940969f5ee050e2592d7ba289e59250448ae62e1684432bebdc4105408fbc3ba208ec1d6e96d2fee920d96c7640eeb4ac4c51161b3a9ff4e61f02b680308c095d7483be02408ca1fda281fdc0b98047d7b8e9ee4a33804f524804ffa20b9cc9782b87dbb44095b8b5f4711b952c4696e994efb7d06f91bf6dc4a1682a780427ee8e8ba2081f6dd0296882fb3a015b400fb0e93ec02433a5d2d5bac85d3e969a4e132814b36ecd132b0b6d2596f8c35b2fc846459d37c7f644b9c2fd0d9585b01018ae6401869e5320a7391516056d93)
(k 9 20 0x5f1144c81e7157fb3f4cbbf3a458edbafa218acdaa31b13a4e8adf576246211e0424d5c06f231995b00c8a5b148ec5d07fcda5788e777c3687e53b266f96c3995f0d3a7181dd4f174363914964213282333848f4d42fd4f84e2103314e22b0f5fd741a99574422e8d60452028d41e95ae8481e293b81afe4312382bad09148060ada204caba2084bece82940aec3fb18d681e8b0db9c82657d951021e050061cc08143e542e1041e5f1cab88c5711f387d133bd0cd42e069cc399d0484c14ad3c5716814b2130627f052e88e752a0ffa463b4fe137c0a2b3498a1180fbceebf90761e31238b5f4b3320695a1103389be4106816749eb76e00c463d291dcba45268f55c4f0b47a7d29415e87a3134966542eab8ba190b83d34243eb48b49215f61b3fd818ce7323af87a4518a56f4045b1d91e490fec5a7d4118f38d2254bd00864be86bb6907f6923157004329538848694916a780f11ddd5c5a3a6a0ff2822ba5d2ae206c3ce24ff309bed22e96df4df310e24ff308c4fa1203c8295013e8347664010a4292b8189f69f1a806745912b14df616d0c6570b879c44a9e9505f7))
(br 104
(k 8 17 0x2a824521f119e4e200c0a231a806743506984031a9461c2cb40e38a55b79d128cab77b0bf434cea558216611300ff42c8e2329030080677eb081a7125f7c77eb0806070179128164e89ffbe47389244ad2118267147829dc02948d30e770db721c269308fd17e8440e770d3097e56c2b91c0223f4921a0691c9fe8d1dfac2b61c492b6b72d0ff65b559acaa02cb53a572afb9d42624ad0ddc56915a5674ca4095c3e05feea6b470a26537238d29fb9d7b11cd69d2282c5b120588f3a614a86e0d0de2cca612a93f60f1feca26b03eab5b6e1201ab4d27b5b96f16b6257d)
(br 102
(k 8 17 0x13614a5d3625ad0520748bfb8a74712ccc95a0ba109e5ff895c44ff24804c27d28fbcb2f622a3c4f81288c24f570b98211d04ec92df0340e79f72787e449a311dbe23b7c7a4f8128ceb481a7903b56eb376046a76a130c1b91204777ca11ea1f3b03e4c2d2fa5582828abf49c91229446c1159f701a917ab08ec051a97e5c609a1c910e93cbf33630925be30bac2616b2248741b3a5a4b8bf21a822a7b065dce5f971409420d4586dbf260ed048e1a8d9c5be032c23641369ac8e1f9690bfe7f17e55ea19d7b274029103cc8d63bcbfa27f9f5825f973a04a20fc85171a123c7ff08e5fd13fcbf25a17c92e4864b49c5447a0697e53a5924d2e731e89e7b1e97e53a5a99b7)
(br 92
(k 9 20 0x4303fd035a87b04210ffe3b892083ad630522f2f71fdbe1e5fd3501e863d60c081fe8174a97605a582d73a15d86730f9d8799d23f6543fd30a899461eea74ac1fe91fa22e0a05be4890c8a4f43b4a54cb4211684e2e10d587811848ff0bec921fe827511ce040a2fd758380a5d1b8f48aae4a8ce4fb06912371911c0475646e8ddc29dd16a95804d09761d8ffe7a85fa57eb0d7ac8af55a205fd5f8ad1f60fc985651ffee5a06b22838453545945d6d2f60f3c8b41a8c8ffe2f116c11ba2c9837d513edd645239688a56c207544362d079e6543fd8c22b2d0782e487bc9168d61b229ec1485c37dd5feab44b4d2c2714afb807304c148bc9742fb9521a1da5ee2b078b5f400fb5db08ff6b3aa2f90a293114d6d2f707e48b6844c1498405c8e535e97ad06e26954ba3fd64d10ff4ef0be4cfd5907e4ac1a944d103e41f909a3fd65ec795d81d793285d773ad2c1a3)
(br 112
(k 9 18 0x217d3aa3dc716410f5248ab160d6959a30925ffb9d2f362e8ea3b2ea88d56430a8995de13b7174b2069d4361bf3636752850645c724510d83e1bc96e9293a61284229b2c836df12b8e4adc7f65a00654a265368cd16ae9d64d9a46c1b1e6d1d83fb368361301751c4ba3a9b4426b251d8a24377905f62c45b0b9ce32792448172b93dc4c23bc925476c959f704a097d7dd668c7d5182962b05ce5132b35a527161fd8b6741143881279d4442f2e40a4e54022edc67425169dc2ba45c724a2779afbafe85145ece93c7647fc1a349da86dc5a094ea3b690d87d27921e8b57412995421d0c13fd93cfa4a61691945a611b0fa4f25145e90514d63bf38ecd22756e3b2d03a844a690da8fb9b92af73287ceb1146b39f5469d4411b042010da09d58c4e15d04ea371fc9274b20fd974be3513e6b872c90257488dc3ee392b72d0349b082750f83444d63769c90eff668a5a43e359d2af9c5a0ea22df1ba55a495f463194fab71b14bdc3f420b54259350eff1103a4450a0494bbdf92022ca552ee4b353ad2b71347)
(k 9 16 0x288ac61a64865fb1deea844cb88cfd07a48ec248d9741e252fdf9f42102fed1aefbd7e8fb12ac89971449f68744712d4342b3bf4041b9085fa89031deb73743b7d74992ca498a136a87fa1e04bbcef2306a125701b8ab49b5687fa1ecfd06e23a3c348404806ecb22b50c4e880956eebece92eb710d42b705c0257228af770c972184c142b4e905ce5784c16b44a9e2c807ca7d8ab225dd21dc2256293f4490d8dd261e1d8bc9c712a4024e9f33825c2563ae045fd0040e0915a88ec2b035d1741b83a34ffe4387bac563b08107db97ec77ba218ec1f203e665f433fc82205643fb4cb8abc7111a4c1e56224340a934907c1e5fc81f3be422383ed14993ec24d25c4ca07d868e2c30f819eedd13be8481a45118a20f3739e4d1ebb3a15adcbb1bbdd6e2b1d96e0f9ef0adc2674aa0774f75b8ecc3dd03e4b76e95c493adf07b747f6022120f43708ac76b7492dc0fdd930dd3a5710dc2df1d924365645054fc9))))))

private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000000000000408004000004011000000000000000001, 0x100000000011d5048000000000400000000000000000) :=
(br 156
(k 8 20 0x328f6b32b6403b7478c287e6a5554415881e2fdc3e4aa53bd1e47c1b8fd0ac520a3936b73d50a1fb68adaf408805de07873fadc6e3e557b16c474388a850d8dda28705a888e0b2da0b483ab51ac2fd3ff93b0a0b0f16e1e3f3d96ef4211bb1482512d9147c7f7882cce09650ca8a470784721792d92998b66b62b346b7aa5f217db142c35b8da29b6907b14cf7c5b0bf58a37ed8bbecd328c5df339910ee116dada4aa4a8dcd60f1288ab7472d998bc0f4a8580f3717efa78af2fdb7ccd6962b040f1fd9cca229cc1f326625a1)
(k 9 20 0x1e120a6743b878d91a4e2dc08d63709274b73255ad016c59d0812b97ed320723f56edc55138db48d2c1418ee0e991348217f9dd1ed62887c7a9ffdae7443a5edcb70393c67e88fd39548628127db8c60fb9d695b2a85747905076e7703619208dede44024e824751dec08d4aac16451eda445310d609a92bec620b3d8be4549443c8e0b03cab7591c0c1e8c43f67b196b15c628b2a70817450593cf6d299cd2d9366902ee1511acfe3c1757cafd3ae2562d628bac6c3c17ea14dc210487c0fd9dfe091e8de3d1c4702ff3ff878c4a28b1b86e2117ea0d5c34ad8b603b4a0cf5041b4297716dc78a0c2fd0f10b299817ad66e238e8d7573a35d6c8e9e315ac8e6289ff37323bfd55a40d61f0ead91e6c0b0f9d00f358beb5739b718bf4472da0b36dc41c5116372091cf62fdceb1664cf7c34a66752a5d2a88e23b4b14f6992282cc171b347b995b33a321c941b049541f1b84e1e03cbeaef21b8bfda405b48a25f0622eb61b10a1de433944320307b4a98a20c431514891c7f2c15b0c58a3621b73284203328c477c8d8a33a0f9903c0fb7df33a1))

private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000000000400408004000000011000000000000000001, 0x100000000011d5048000004000400000000000000000) :=
(br 138
(k 6 13 0x4e95476d21a624c3378b4ec4484c3c822f914d8b6f7920eda45a7bb712853857382c24422350f0b0ddef25062534fb869c9df)
(br 88
(k 7 17 0x2244a8ee93a5d6528d0d88e17f86c2fd12aadd6059487a296d415a83f61b84a4882cdd056b7a11c778a572a82d7c74a6cdad23b168566d1d998d78a1add2d23347059a8cd89688472083e41612f890c550dc6ff699d6d1a4678a03fe5b03f48b62fb6111c9d03cbf6c5332d8b66c797197c086e38fce6cb68b11c770bf7a4aa0d8593a5b97eccdb40bc585)
(br 92
(k 6 12 0xbbf7608acb443368b4857bb34765687c90cd4c430d6261fe9b4870e1e708d60f62b84dc27e7c4ecb6578cc76a6d2116559a1f254b4560b99aa62d337bce89d0f1d90d065b6f)
(br 100
(k 8 15 0x5a2f8ccee917481e0f995255ce1932ae92fd8fcabea07fae747e8e5d2274e66912cd87fb2a7ff4705fa4d9ecd25b2fdba4aa07c8fe2cbb01e953cc885c5f924897c0d96e462da441214ce29bd708b40f473312282f50685a570bf4ee0bf4ae2f9371a46f168fbb72dd9a64ba4fcecbd1dc25330be489d64bada7a40f0b97a6485cefd414e82eaed232469d74e85e6ccd06e9b722cefd29aa8ee832a9db6814f25dfc4da9d14d3a5566cd9924a2bb1)
(br 96
(k 8 15 0xf9e9b7013c1b774fb9d22b4a81ed67bc92741589db998c94510666bb649eeddd30a7abcd06e903e58402f9377822b749d61f07c9762b3da0dd3ce614d8831303e278207c984ce2c377494c7f3094d2a5da5eb5d3ee3ac4cd69730a6cf7921ffc6eeb3d809158570f6e0fcec1914b72ffd2f2a668e05f92379b7badd061ffc6ee33304c7ff01f3fd01f6e23834cd1687739b21f9cafe32fdba417cba41bdb87b8c1f3123b)
(k 9 20 0x205066e5506ec5045170e553c4ecd601e244da7240f6c97c7607fe5c45d70dcae1ba2d042e30e241b8941f2836d0f1028d131a85c06d603d8be276f215c3e0f35b481f20301ed2e13bf58a0341f2861b6d04cae03c36da3720a286ed7123bf705d2a0dd8ad60ff88a3b2504c45d70bef75a41e078ecaf2435ca85c3b0d609c3fcde347aeb20c81297385c35dc4d1e8fd6a755707706778b00f90f459588369410ddb8f10f6e80d2e50be21f6f63d214e1c561b46e1f4507929167ef73080f3513f27e0794e04ec78b49ddec20c7c7e76035dd0a48bd406eb2043435076b0769a07158bfc3ce51b20db998663b1a7a4535ba0c58a0fc42634a0d623e3dcbf692544ac507a44a83f61fc92f90c2e661c8ed9241030bfaab86155b2d22fdb99203ff768373b1426a907c825fb77bb4ac7a43be48042e5f20894ccd4224f26bc97b8042eb1e91cc2e4533850ed922505f69129b8a4d14187f48b70f3d9044a67024a9820ff583062bb73f471141a9044ae93ffac40b81d048a3b129984a7e8e04a2b115ae4936a63bdbc58563304c8b0695856d22541a38bce93b895b01a3f0f0149b4576e0f9588781f061b835160eed73722de85c06d6d3d2553d88be919ad906695b96d0e1582fdbb25041eb17bab85fa4b77b2a87e7703479d))))))

private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000000000040408004000000011000000000000000001, 0x100000004011d5048000004000400000000000000000) :=
(br 98
(k 7 17 0x7fde47bac47575a2737c43c9508b8b321f7b2643e5b9206a5166b15e5032e4fcabdbe22a05be5157fb48941f08b329541c5932bd4790b7c16255b851109a453321f1ee0cc564b5d6f82256d0798262db8eaa62509095be0b5b3043e3c94e0cd3466619a3317e43d6e7bf16f)
(br 78
(k 6 12 0xf7ee33f5065517d1e0b61690846f0857d5c3500a74814737cd86e213d87347169bd86642becee8a0bc51a5ee854db17042d04884de698319c426f6533)
(k 9 22 0xfd87d5c5a0f09fa7b0181fb33a74be0f0bed2e1701bcca9980a49e7c1727c254d2a1546c1e17e84e9d04a3d1ceede6237a745b23988ce17e9dc3c6f2133b710fd68a1ccc458356c1d1e835565c9d139bd2a3316eaebd009dcaa0ff69a555e84c2cb727006190b21671dd223a1e2fc90335b568de5c5326b643a29de8b56e2153b0f91ffd6e0182d521277330f032af1790a51631b0257a1f372397a097503cbd33350ee2708a8af434c7dc29b148266910e8a402270ce3130834cc19ce94c47675f027573114fb86d4517c82453bb3f5802330bc88599219bdc621607cec483ad909fa876ca981164858ab6ede05998166f017b90816471bc669b5b87f240f99a255c06144cef70699bad056da42d25eb416858b6f6b10f2956c8587a6f24291a85ec9d762a557f6e2aa5451d962b492a8b1696d6e5bb5cb6122da38133a6907884cf04951858a892d8c2892dab9365b04fd5f0b17ec62ded22d083ee1882ff2985c5ac5a96bce93a537b0ea372091fdd2a121d48a1767690863f907862261fb70693fe9edbc3e42670633824b633a54aa6f049881f67b21c013de5d2af6692a83cdf924a068d23316c59b44a311446e229bd048e378b48e4ff1446e1ba2cde8247730ae4147228ddd5ec691142293fcdd0af6088dd9c456289cf6ea411b1bc242fa29bc690f1bd1c8664ad2644b929d1ec21f2b10b7384d3a2dc90f4da0c62a61894d7e37884cedd9417d80699a082d6c5a03f6d18902dc607c8ff6da9b0f02cdc00fdcccf6190ce65160fc28745a8147df)))

private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000000000000408004000000011000000000000000001, 0x100000005411d5048100014440400000000000000000) :=
(br 92
(k 9 18 0x374f2956b90c874aa7c1cca81dba121f130f426da0261c57409d82fe9db6cb8372a97f43e6f06193c087d0f142899dc20ffa7d8b821feca9126b244bf6c501ff4bb87b40e0f910c0fb17ed8a7aee87cec3b956131476510fe688a571bfc21070bec3b0ed3924b8ec2601d0ec27f0a40e1fe8bf6c13bbb56807871d8763fe9b65f24d3ee04e0fb34b847686976bbdc5a560761d91fbba87822fd87fa3c85fa0f81f60db103b42d88438286ca5898281431ae5cf558a9c380fb0380fb3483b551fed7bba8615d7a0903a1a9889070b84e091943a1ff5387cdf1081dd0394cd215c3a075387cd36899822b83fe076723ec2fb4394d3e099500c560af361421ab9fc121315a882b0e827c4071335f70f21cc1359fd63920be4891a4451ac5b5b2a1f66e08af240f64b78986966ac727140f01ff6907e4a0c56da15b14da2d659d)
(br 100
(k 9 24 0x135cab4aad2e91d902eb0bed068fb0aea95c91f6d20522ff23eda6b45b3607c89470a1c4d43a9954b74795a27fb8c6cea371d97922eb1d9ee2da4ca4a9296e478dd86a61e0f46ef60b99cf21e4f844da2694d9d16114ba1b0ba69dcbc613d9db48365e4ba9a0fdb48ec1f2064762569555706e3d9b48902874685dc2d207c8da4b7a2dd2a8708e797b078647627570aee16bbd99e34436badb49c829cab85ecca27e85ead912ecd2251903fa22c8e6d7b74b481f227e86522958d26c26105ec32da01a3a2d5c253b134673ca454c3c0447d8ffa874583c766d2d81f2121ed9a0cf48ec7b43690e55ebd955a44fd95257843d8f61956f69ccaa5b6997002953ca9878ee48bb298f51d95de584b7d22d2542e14c69f5bd238b42f021ed4c24832905e6e3b4586e3b95254be11470bab8d229749362d3680d1c40c8b34c2511741b716e07c8f2a65b810f25b006343aa669450dc0f90a69abd011a45d5c0347a016d5366a6c5d2b9d5a5d283933203cf6a63d8e914f9bd52abd15c8fb7b371ecf35f411d6da7b4717c1a1ed203fef20cad83e4872281a1e22dd68a472083da7240a4b60f69b774ccce84caf4be3b570e84e5d4ea44995b01f2e75496d366d3a674247792e1532b13a1e2981086d4de4b6da01f681048750e03f61d06f89b5e54c3c07a1cb6a7360266e553a21874945d1d824095ebf8133a5b2bc9b1)
(br 134
(k 8 18 0xe96c8e5e85fe722432730e898ed0d3a4ecc8785fd4283a429bf45d20e1cfaec1d14cea37744e8796c076b9a76412e11d9167aa3cda3744b65621e410496c76a7922f8beae09021070dc90842fd8511c765b37424ae8b0ae0e091b1f00e393490685dd45a3a08130687c690699709486e750d82562cb6e7885fae7049741bcf8351c0f122a617c81f2c1132a8bf606c4e091374db812075b1956e57fa5dae1aee63fe83e582efb2df38216521847412e8dc06e9b74ce281232a9ce847db044d8a5bbbed3bc392084529d64dbfb830747d5c792e93b2d)
(br 102
(k 7 12 0x27516f7299842b436dd9a79a04be6b128b86929c39856eae8e01e2cec250950644ac5150407d27b968217b40a65d20ee8f694c915ed36e98b15c17ca3adc25c366c2f92d30ba401fa4f68e6d994108ed217c9cef7e925c9)
(br 162
(k 7 16 0x2a62da4a6cd4a8810bd5740a0c3c8a6e22c5881454116ece65295d017a9a543e6b58dba0c3dba13d22983c371170e12358dc3f24511b82fdc3a9b25ec57b742f92b7992d08a6e428121a1e1b974e90f2d1146ef62a56e6ecd369ee67dc348982704a0f491a3dc6ee76e957489fa5a12b0e5a09ba5a72439f49ee64b123d0677370f47)
(br 154
(k 8 15 0x2f9347a8d0dd1706c51160f4517d5c061b80d8476c54301e8a268187fc3d4682fd5c8be17eae57aae86a7d2017e88adac513a18f4ec57e8dd8a651d96bd83fe9cd0de21b886ae0117b15e45bd203884122d3d83ff884baf22d4d9ed1c072bf4f6eb4d9862cda839210d2a5a254ce2162b4855992422937410212fd86cffe1e87d23a4b5920f129dfb9923d4528362b4a182fd418ec670fe43cb447d9a4c5b13148e3607ec85060ec5a476162a185d16889848e07c187ffa4148845a090126e0d47024bb17d26d41b7)
(br 96
(k 9 18 0x62a0c09cbb7a0fd9341fd23283722371752e2983dcfa41edc238ff69f5a8dc240393f50a421f04c6b1dadd74876b8490f142bed6e4327ef395e3b73bd87b5bbf90c1d1ac13dfcf2e488ffa10d0ea6f64aa1c7fd5d0ffa1b090f8f63fe8364789026361f14d1f6c1372143a0aea6077b4897ed833e1b84837f50c85cdf91ff6d57fe05f22151fbdf0e21ccfd37e43ef7832e2259502027bd830e02227127571ad46e7fb1446528a9b041baffca2267ffc59b034f37a9ba3c099df7ea12328aa8f4de88373459fa139bef23c120efb536ecdb9ea4725fb890fc90097384cba04c24bbde7b3be5f2704a6e9e108e17f715cf6e0be50cb73b11cb713f2ddc9c5970a6dd7b00e024bf6a62f9c90a23d2b976267ff42dba54bb5687bc95347b0cd829039ba9b0910db94e0cbb1d94fa4e90efd7a834eb828974db807b7c90ff7)
(k 9 18 0x3dd2a7b8868736a558ad2760de5c3e04d2e368be4ca9523ed14944110f140fb045b4c5372a98440a19b42fea0584815aa34da147c5862cec6d2ab582508b697516cd3089b480e8b2a4da72af4dced4c4791f627ea44172b14dcdad24a539b23cbacd4a82fdb4b14264a360d89c6d410822527fa3c3e7335882ae0903474d43b1292a251da467c3a3781738afd8547c90573735876ee4115d1e77208dd1c846d4797a6e079ac0c611bb9d0682ba4489419096243c2520a38d83589b9c76ba1b01e26e7bb950ec370f1cd04376517a393706eeff732120c826520dcc246d85fe1e3603d74399ba2c24821b0f51e56dc078d93587a3c766e1dc584ab5034dceaee4114c3e4100a3908c513904952e17ec53f10a6321fe895b43c2710894dd1f20a38d8bd1df71e130f090ec820bf5022b82402111b2286a81328687ae807370d89c7a5d0dc3fd738f45f6039944f89e044d575e8254dae1fe87dbe483b358184a6b410494cbf078242fb0beba2511715a4a7ce11cd6890183c76ba299bafeb7090dcea0d03c7c8204da51c860c139155c45238e976145d3999c674505e425d1d9347aae2f808423a1281ea6410935f7e9))))))))

private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000000000400408005000000010000000000000000001, 0x100000000011d5048000000001400000000000000000) :=
(br 160
(k 8 19 0x1a98cae86b7428fd3a1e1b80bf7cc4c7e3ffb559b060283cea1b114371223012898302a3e2813ee0c3ff89b442fd3754a3fc760796e43836d0570a40e4fb78828ee7e4e8b80e130d0f07cee85d368d834294badcae0a0bc281a634a89d209be4a443af1766f97f03d74b73b834916d560d3f8dc77268063f3d03e0547370149a1b06e23244402bf52823ab9e89a07f8d44445269484fb028b8722b9e4f4767f26cab8928ba292b4dc5d00c823723b85ccc307f26fddb0ba1e0323b189883250d9aa613bf4ed6c208ddccae2bc6edb2ba541f28323fc4aabb8879a080f0eb4732bf089ddb498a9d78b44788bfd560f923ec13715c4fe4a692d8b6c205df)
(br 88
(k 7 14 0xd41f21d65fb8903e7346eb15b95e57c381c6a2b07917fa25c73ad22940afe1703db82fd588ad0c224121e1d1b06dd727140d50edd4a0dd021ff696107489695b05fa3a89d0c129d39b8c1e0ac4e1123239c6b79d6900df100a560f17ef581d02a18d9ea7762bae48c50f1581695b4c93483c17e81107ca1b68a5c25b25)
(k 9 21 0x4a8ba6283cdc319aebd845f0dc3c6f11d1a3eda47f85d411bb087fc6f0948c8e1ffc1a478903c460788cd66e6f2fd847890ffe372385c3f144c573782e8e239b624031b91ce823250941feb6138a4470110446470445d06809fff9cc323b09db4a1c0ba56b4050792477ba61255929d0ac024d398c6fe9564a741f261a541968224dcb68b1305e74413b791bc8ff112e32db48150e9507e60d2e08c0a5b1f9860d2fba2d15d281b1bb48b47f159d8752b050ac27264c3d75824721e8810f0f8d47ad2ee3f529520bfdd60524b9c7f20ff9fc34a243c71472e898eea95c95d0cb70610ae54b262ba94b4894e9ac1b8981ff9d10baaba6f0d93b061e9308c3b373497a5ece9dc3c8e7a41bac36855c8b91d8b60cbd1c87b581e1b474d18d7a216248eee2743c8e394d07b062d41739505fa711da4cd24e9048e37b49e9723d239b40f900c0a9241afc76d21e3586e062302d59485c4196dcc7a419c2e63d770d41f4a0509f6eb35876da47029485c3402a2cda1f2dc18b4ba1b4982164a4cb6471f16fa80bfcdc144e5b2e8f43e1b0260a1f7586e24461264842e60797fd4050905fd22c2414e4341f0dfe3d0fc18b4078145b92a5eb2e926360f9483514838e435d4c91bfc1a634d0d44605448b40f90d87375a4c1b0649210052d892e93ec212ea25d61b850847605118a71504aedc61d7a1d2a2d8ecc5068f56a5b294a8142e1b4de05f12daffc3d2055d72a9529123b17ee541b369bc0a521e0df0d921cc28d40d0f9d837f1219b4760a9d06d125d5b1195db89715f39b4c32625b1)))

private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000000000400408004001000010000000000000000001, 0x100000000011d5049000000001400000000000000000) :=
(br 88
(k 6 12 0x1250e336487fa6883c33b70ce1c24e49ed4b3a1aa757e0f68817de6dc63b05f6bf43add8403f2929bf7044ae553766c57921fe894663fb)
(br 148
(k 8 21 0x42fa1038cd9264906c907a87bd34e66308b03e7bc1656a12ff81ab1917b656009355e89c8a052f0188cacd79220d1684468df656a94b88c2341d09b822008bcd42f49b38426b03e487a98bff4b9247f47f89b425b17407dc6b018bcd7539514ce63712df89b0d9741a0f0be1353078ce2c093ac48051349042032a8696c460f9302e0f19c592426934d2b08b87449583cba931483f907731cc0e1b118c301958cca62983f68663e029aca4dc0f17c35bf569df0e5605d7dcea6dc0b04d06e720e54664fd0040660917a551f61fe82c5fbef8327eebbdc73b79d)
(br 160
(k 9 20 0x252dc7c3fe87c86aa02436570881914be630a4be1e2e8667b2917d2a1f473d0ed2a4d08c361f1397cf6a4092d87f607a48ed2a022d8ea21491485b41079d6dcaf0c4101a5407f6f6252712456a14a8e80db27fd052954500a74ae0b004297981feeb0d89402376fd818523705629e11b9fecc283860d8529545254ff62ed842c4a6fd0294d17436576e6094e84921e008bd3aa15b802a915d6b25543314852951d154b69d011f85004220f0445e1f01ea585420fec5621b241e955ff856011ee1a984fd4a996c3f3abf0cc1ebf21aec3f6e6a0041481c037697c3433853a0d05a48ad08a1d08ec4907df81f209b87f637e834b5508343edc431ac7aba6ae6508721d05f65f9153060f4950a18331381cea576e15adc7357e8e73eb51ccdc490fec6e24a18ee483fb509cc566e8aede740f914bcb74a9b8ec1b178fec3b254920d1389e105)
(k 9 24 0x11416953ac36d10580e1d17845520747a951de08592a458e622170747a4d2f0df20907bb07a972d8ec3b82161841ff4fca6d2a3785c5f5a5f927ec38f66b08430a57640b36a1a91d8a1975d87f67a0899c972f0f41cdc072545e7f256ec9343cbcd9528702954de3fb1d2ed863d0387ad60513424a9338e8780a6c8dd527656a6135d6bd3fe83ece14d537622c6eed33e0b09245d0f070c105bddd94c1e22298240a568602286d91593f4bb0ea543fca81dec57de7207c82019547f6cebb26a5c35824ffa09c7a099b1d87f60f671584d81028ac3faa63941586bb078ad0f741f2545e8a1a91d0a25410f5bc2e111591e48119ff4b6131e83d4c2d9be42fb0fec531d8441be6a4761f450ffe3b12a0c3b741643134dd4394c36820b6109b366113e269b60a083c220b49c908c262556a1c172a66bf0dd1d61a181cef05aec0944e54667377aec39dd88876564fd1548a3307f72ebb15eee494f84143da021dbb0871d268066f04814f63fb14dbaad0f950b84457923744fd1fd8c9a90a4f68905006561656ca80a8fd8703a4fd078bf29549339d03fb05d8307e53b86390f209985c5e7b01ece4d9ee544190604126625466eff238358c5ffaecaa0f269c82699e1b8d7a552900f81c9073d01e211e83f241333da1c5e99a546e0f390b8aa3da0b38660ee62e8be0a4f97c420613ed0e491da088947214824917aa837c3428185e031b828635317705c633175243c7792561e89b2a225160a234f88d06c486cdcac2111b5c5c0d828f41c55159742e1b8d50255077393b7))))

private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000000000400408004000000010000000000000000001, 0x100000000011d5049001000001400000000000000000) :=
(br 84
(k 8 23 0x3f90d6cdd54fdbc5a47f4a01fb81138842fd209542db883e6b692a9786d4591c6e1b452d9042f02a2c8f0e7f2a8385e572a9fd9c1b2351c8a550396c1fcd0472d908ea3e456939c3888d65b6093f611da46f971dd90a05c526f34fe2e34873608f6a41f0da2d0a6e8a429fc7ad655037cbc83fe8756b48aee26b4795114ae6b18e047a0becd647378165457888618da689c7ae21af5e550fdf4392f6b11980dc5e5fd69a506d0e6b42954460f0696d1ba3814aaf607fd3623f784d26792439a4f6b15bdf08e3d3595489cd711fd5205762fe454d84dc6942335b9c0a1fda6ccc47314ccaa0f03cda9ba50bfa1d3591c177c2b3b052273591caae20bc9cc3ad1a86e9123815c696847583f627f835368e010f20f91fa6e240388ce289a56f9991f634bd99276b15bf7)
(br 102
(k 9 20 0x496a8ec162b438de0b1be4c450e9cc0e01c663a0286c939b17c883ac122a68663b73977b24f7437c89cc3a0e25f97bc179c9002999e471c9d566925ed620b37f099a939d13f60d1eb8cdf0606b529317a1441459dbdb749210a47877b19ce80f4ae93e730e18826af6f20f4d71ef681c92f6e20ae82760d7884cc22091e760c7b71986ed1e83fe20a75e5c466496f50b489b9d13f634a4c1a3b7bc913b364fd9ae2ffb4b84cf7c332387fa106057b6f8cd7fe11ddd060d87f2476f19b7da644209ada47a050718b8f45322e2396f0843fd330d37c391b2381426690495db83d238848a2ac4267ca825f018c9410f8b7472b01f381c998bd227bc90758646038525c9d3cadc23058f998713ff8bc76f66a059144122cd811b24ffe49186c41666560a092567b44cd8ec17be07e466d26497fa3b30adcfd07ee364be5702a759215a1cd2c905cfec915804d24fd3ba9b78cc0ff4ac1a0d386671c97e45bedc11a6dfcf20b41a77dc852be46a494983fd9849fbb77b82bb7c9912e43445a1492560a00a44162b2dc9fb34a488c0589abdfa5)
(k 9 22 0x2e96ed626c3c6c0f3f94d8a1e8466c56ea4506e9d0be4aa8b23f4768a1d955bf564dba9adec6b02d280a0dded142b1ec56a5256c4d2559b668d8fe7b5881e451e9a66c56eade0599a232aadd7c0e914c600cc61e6fb72dd021708a9c18a6495b814166fcd331bc1617b0e5524859bc17c8bec1cd142f341f93cb4adc1c525a43fb5ba38ccbb057b0be7b24adda44fd15c996e2b248921e1fd82c87eaddefdc228dde56e1182e631bc18783ffc1b782c0b93a52dcaa00e613a9ae1d15223d10b825d385ac3d429049d228ec3b48385a4228a2f05b8add55ec0891c2e1648954464903e56e569bf70448eb71fd857c9ac9376dd00f0e4fd7b8784383fe7f15db87b347fa03e694912441e3d048d91466668cc10fa91fa6d0be5a4fe1fdbd902271c8727a0f118dedc1987f6473d078ddd5bc30a281094c3a554ab48246c7e3707f60a1ebab79227b0b14e94572792262a87f69504526015a86da411276930d80cd61f9a0fed36170ddcc972ab592a552382c6dec1e914115c66e4c16f6b11db783b1ff45f9a1b903223d25e55ec26d147a557b029c6764b9363b2abd83e464dd7241dd9d2b223d1c65523affc5fe1b084f63d9b87a2ff15c82551b39b79aedc052d60d6e114aa17844be69193e32ead0f022b0c2eac9e685d28da09a38ecc93483d062446c8a179c473488ba54530a229a81d4e90c3cf60a2bc3c06d2229227327ec1e685fb802f3ffde7c49fb49e6b8d6e1e370bc340b4a0bdfa1)))

private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000000000040408004000000010000000000000000001, 0x100000004011d5048004000041400000000000000000) :=
(br 102
(k 9 21 0x649332ad162855fa7ed367100a623386451a953114835a27cc492b120b88c6311486c3664cd0e2f42fd0ca0c17ecc9dd5a8707cbeed5693a673e62398857a5ebb80a7fb10e52095ec7a0c04af5ae9916b8cf868629d4b834d4076e250581b0d12922256a8b88c0dcca043f611846221198c2e0d40ceef8023e1ff44a4557145beb739a044cefa5cf21f4080862810d1cd029966adcd400a88d4cea666036909fa991787ff608bc4bbd8b5831e0fc8997b770b562824fd82cd2a23b84da6545ec5e056f8d8f6056fc2a4c16699100b8cd349fe33875cc013086d27daf60b34a2817eabf4227fd915364b80af693169a416e24b9bed23a1a19c5748844d7ed3fb8bd87fa75a34b4d24fdac497244ba44cc690b03f2f622b7c17922f58c36771e8eec90489c646106724da0cde888a28316c79a477290d06f90fbbcc20b2d03f70b424a2d44510d0ee7a513c99db807e8ed453fa6b8d32e207c8c2992d264922db75896a85068764f24b727ec66ef5fce96e790642e014cb27ac6625696f04617fc6d3af10482c0d85fe99612d00b616927ed379a09fb850b12c189d299a4669fb018b6ddeea208a0291851189429a74046a033fd89f0c80a444b7af7050426b6893922773dc0c00cf826246c340d0880527ec3f22516aa4f202031f2dc5a833981f830d22895ee12b6a09862d4197c1a13a2895bc713793f66d6b8c332c14d82d6f92228856e34858b46291930636ead4c8b4f25fadccc2ffbdebc332513e176b0d9040623136316d2569dfa5)
(br 88
(k 8 17 0x1c73a498557b13f62a93f7377e8d3101e3103f8db40f927eccd5b6e250616d1b314814c9099b48557b569a5e4d103fb2510d3666555ba4dec4e690b4d33a79c925c7a6b1982442048cd84bd0486c420d82443321486c14343310818f621139e53b9209cc5a7dc161a21badd63c6d62503e41fcbdd92da1578c82f14d815d48435018930f86da8662f0c83e1a038927ec2421078c44a0301e4e213c8085a310d0340612360ba50108d9d465261e34417e86dd68d0b17ed261e256293f69b4ed29ec2368a74610b33cd)
(br 80
(k 8 18 0x1d4451b977325530a5437a34c2620d1bcdc82212adbbd99ab73a84da438834c2f6698904e6f690ab6ef6d1024c2da4dccb346c2286c669ff45f7913693683c2c351386cb4211d691048d9e4050d9083e40913ed36da0de88bd6aa286c5a831140a36432de556941899b41e1605ac45a030681b0d01848849fb89a5214388885c3fb0346f36f617874e60eca8420b0780828c10166dee453266814011786e42208ea29b40b3daa88c6dc630576165a05a13d50b3d86f364fdc483fb1e90a8a1f368c12abd9b44c55162c2b5d509e6b8c272d75c9)
(br 86
(k 6 12 0xb72dc2ff2299b24841235afe40d9acc41f266e880fb0ef0a05a534bd403e97ad1a9500aeb5f5ea2c1858695687f6360925)
(br 148
(k 8 21 0xb76f06a1fcb69294c2b97e153a178bf61e87027d8cb543c8a3a954bed115f22fd87b159d4c009651a426109a011397c5c0657274548dd5fe9a66871a41e15f67f27dbc4854e0c0f92746607c98b244c370dc8a1aa343ff8dd6401b88ce0e744c030691506db272d048b3cba77345a39af4668cc9f61e6319da4d4060df70b1bc371bc140f2bf436d42d0b0a66a05868df4437da894da31230cc223e1201f9a163abad32d10796894de1a84a02620282c6d05814c49ccd1990833cd7908d33984c5b4f22137db82d9134a6c6e31018161bee1361ca6e305a6c350786b226f754c848d816a88dcd2752283b8149f79a8d0f144c4c5185e2019cc6a4fd1690e79cd13078260f8d830b1288d05a1e6134a6c62020312b38d80b210d0940d3a9b44a0b0f0f86c03230989)
(br 92
(k 8 19 0x30c62f101066b4e2269501f62f9a80c5a088028101d681f61895203319ec2ef22d4d29802bed1053590101834638a1ade5061f3a6617c5f6ab14cde44535a34ce22a34d64e62002035f006bed55317c66df079ad204c24226917a3d520cc678fbd21c24d2c21eaf42715f6730da8866148f55f61b372d0306b6a83248c483610df708a215321cf61fff14b462c3826170c881110bd7805eceb2a9d40b8bc230e436296cbac7040c8ffe134e8bf79a1e1ecd67531955845a1eaf55e3155e5f04cd0ff70ee1ed3921544fb468d5a479f7608190df279afc900a3462f6036d)
(br 77
(k 7 16 0x171ee5a665e9298425114b46e144966c0a4713a451fd9998724311986b22d4a44325a05214dc130287d2a40e4a3808053a968943f1a01506f52d0f5ea37bd0f8743ff85307eaf725ea37010d7b078453158b344203128b46730884066d3c9a52a02095ed6e9534886340eadc02f61a362b9056e75029840da89cc0c6d0285a250f0f86c34310109)
(br 147
(k 7 15 0x1e1a6f1046e214389f0c8a40fd5eb88687c6af6032dcf6d11086b8b1b81456c387dec433a66438d46623018843519bda98411f016d4421182902ce96954da0f030b4066b4d8842d5a83c0621330aaf6ea028be8e4a1bee3dca26f7b5f8622a9bc66417b751b)
(k 9 24 0x772f9446b3b82299538d05a954cb8d4cf20210a3d1396b587cde771ad1c2d9928e48132d23a6c3fb0957303f27ff36a99e404239154c666f3508ec547969bc47134d9b43fbc91bc5fe825e91428969986b41238c6dc198a4b42e510b4a6833209d1e4ca0944b4ab921a0cc1abd6b2297a17f8cc81b7228989c6b468046b274bf62fe98c4c4e952d0348ade37a0992b7850f828e72d2beb4f23cdb89d335e8694c535ea5532790113a990fec7a5a6bc93707ade378c6f41181064453d15c9e645b9e5bc032a0fecaa9b09c7a320fed223d459ffcdb920f9bba8ae115e87fbd0cb385c6a8b8f66417d9be5413514d67a008f83f3e27ef2508e82268eb319fd32553591dc497245114853321a61064191391d321a0c91c639919e4ba8131287f24273a9dc3e1a0a4286fd9adc53e4a14868c4dfdc67137065fc84cc90cd82491311c8bea851bbd81f2de3be46e5148a05321907c4fde4a0dace132e392f63525f7299061e4200ccc4ec966884de46adc3f988b59c4253bf0ea87d526d5439d7a13114c936666b85c668fbc903e5de311350ebd4c8a47a17b7026eb99add4445413aca8144c47a2699b74aa4b786f252a9dd025114c684546884ea22171be545bdd987923237999a825c937afc6619cc85a33490ffe19199be1c045518fb82d1fd8012d379b8de921af63dca21a3310985b47b9283703495ec27f72d0944245299eccc2569d11b)))))))))

private theorem closed1_10 : ClosedState 0 238 (0x200000000000000000000000000408004400000010000000000000000001, 0x100000004411d5048000000001400000000000000000) :=
(br 78
(k 7 15 0x27106cfdbb388d6f506a0d762051504d24fdb7c0f2ba8b5ae31da0c2545a0c8b3b249853ad24fdca852570eda43a25f77b0e653eb10a55bc0e6f8b4b2c137e3cdf48b444eb6564b5749d3789424da1ba5)
(br 162
(k 8 17 0x8a017762f9248ba05f45018724dd9e41ad222842160df77b0c5bc6f1883edcf73488b0146858342fe524e28eb76b114319302ff0b22fbadcd74a085bb017f4a9c431b72dd5a7120b7cdf9b3542fdc8902c420f224344c5fb4d82bee2d260f2489a6c9fe67ed29bcb401fa0129a0935b28a02dedac460d59af66f470781fc6288bc9a1442d125d228ba3fb0796a08ae9c49fa7b9506f9590042144c09447f60f4dee92671a545e3a084f63fb8d532dc9)
(k 9 21 0x515ec085e463bf4a22694f7ee6f0714adb89486ad7b378ac2b9c40e6a388695a8501024f6210846a85611ed3e7f90847629a9085612489824a35a0ec0cbb5d00a185fb92a43d11264962b7c3f9d105127d85fa72752bf461eb0b02cba0160fb5db083f2d193035240b8f210c51613b50930b048d41a271229b7c2729df8966c270489fe01068843c8910891148be4d0ec36f4a5a1d87a043aa4942b090a1da458c722fd244a3d6b3a20047a0fb7bb161c3550a915921b0c985f62b0f52240872211d591446fca4bd5825618512eb45a889538acc0801756f0dc98b2247351207c95824871a8efb92611ff9a422d318ea6b8d2a52a3aa60c87322d21743aa62b0f136f83d0eea985361cc1cae1fd8afd1d06cd76a6a209ac164d98416366303a7107178049e0461ab8b24581042366b06904c2408751416a60df2829b62a24c20110402ae1d1870e710b5bb483e219fe051c4c46c895c114a81d14c147a2da4940b178946970a5c04329505a453fe8023eae8d8514c360d8980738b15bed12d9b1ac8f4525e37b094260444c754881c94d29521d1dbe3b7b378956907a942de7241025771455b8be416a51643fb6f0ff47be36d)))

private theorem closed1_11 : ClosedState 0 238 (0x200000000000000000000000000408004000000110000000000000000001, 0x100000004411d5048400000001400000000000000000) :=
(br 156
(br 96
(k 8 16 0x27d9228fd609821b611d84338dd8ac91048ed4f9c0d89f608881112bf707ac4b86486ce2785610bec72c390e9501c8ff39092e81f0042ea527e94c1c610dc1516ae06a050083ed2ac23a52ab605644c561605c052f7a93ed861588932a5007c9ff6054a014ca6fad74379748c3e0517944422b3ad0424050683d1af52e856370280446512e84c482887657051a5d1585ce8423fd82dc6c10c8749201924ac3febada275832992083f42b2884d291e8fd1055a04d29262406a8867138254696466c4147b8cec4114cde5620ccf3ad804eacda14923b73b040fd8326a851479cac2101812a22b7301fb0d609bd172223f4568599b7)
(k 9 21 0x53468745fb23d0a374d0eff9b2cca912511083a286e514586d745d0d0ed16f5015172a489b93edec1e1f96e4480751b734cdb44abc121665be9fb264a216ea29907eb7c1c3a1a39d62410be61c738da652417a9836af6ede1fc5f943abc92a679738561903ecb2b707e81a2b16f364fda45377d134a6e9ce2886a2d82992cbd8ac014c8ac99368d93f6de1222c1fb5583f2d575e0b8cec77f9ffe81589149104badb42d6c59019d6371ff5227581d1ac10c28fb1a8294d22b2691342fcb0916518d02f922407b55c893b8e81f890ff68100a2d04a21a815161a0ef68a3da6c7e1b1ec364905ad8b64e0dad40a0d21042450b8dad40a37571ec6917e492951f8d96c74411fec7e051b82c24108d8dd22058d6f012451b81564015bfe354894d142e941b1fd8cd4883ed4a5b2b3048a27d8914d8d8348ade228ffef61fa48deac452da45128d08a1b0b07ed139a3d82fac1b49114b716375d1189817eb7c6e2e8d827da29741c05088485d9b3ad22b30222c7fd5d8e4dadf07e565366faec6bd9aa690287fb0bf516eb5d24514563b95ca228a4482bd47e85102b78c82e415587f642f66d1b6944626ea3f90c3fb0989c672e91fb327384c130939e643784f9e2c92176c41236df5b00522b083209cd597383087ec1c4d2f5e8922f6e49aa62ed280cc87fb133f0b2ab229a512b13703fb13416f8de451f828ba092f4ee26809fcc80ae70fecae740d9b96dbe4d179d40fec6fac5bb10ac47122e88c7e8b378dcea1309225168a0488c8a75056de9))
(br 96
(k 8 16 0x2dce86d3201fd9bf9c2612892ece987a40e00117eaca6462c2e70d55d9b308c21fc9080fc9bf23bff566cc2a7a2354de4923f43c3fdba46f5f80a89e7718bf41b9481fb24ad46a6f9fd84b3f4090845fe76a86e8ce84eef354563127d984b91b0c6744c512e80caf9489bd320ac269d73a654522312dc991ff79c269d0d0a2319b71a15ce13fe64de5fb07e808865329d9b18f58066f299744106ae45113594eaf83fe87c34064caedb87586a34ba4951914d020a88d4df364239c84336e9d095b08127d842bac1f2d50dc251fec2b25b0ba5)
(br 66
(k 8 19 0x234ba69229bc511a43ffb78d24608cb66d10875a56f7a3d914342e8231042be3ffa2d1231027da2d747e3106f4db9b8ae81048ae04a046ae65146db82ce8622da2c6e3c9b4b76fd20e017ca288237fc825f4aabb7b4ce858b62d9882cac3106e626f41849146f00b8d9a794680c0d1141a3ff9ddbd0516b60a20d17f828de8902a2c428a0ffede1080834de740380c91b936bc85b0d55feae170bd6f69cd9d0ba5)
(k 9 20 0x3c8df4fd98974193db7b48bd10a053f615d05bc0248d3f66227e8aede743c81f63b71b35a4091a95c06c12144f9486bd9749b24bbc5eabb4b78416f6f9ec9fb06c9fb5d81b79901a49608ecb2d21cb7c9fb29a1de40d90492a2289a4daad4c86dbb8c3fdb9151a1076edf4fdb4b04c41c162880fd5c88fd4d86d722fd922eb4d1447f36e9fb4591410c8864410360317ed16da4fda14aef332215e41706bac7ff4145af8333a1b66dcecd0886d22488353f76ede18b34da912e8ac9b4c868ba1dc5cae9b03be0527ff4fd89dcd5b86442de1aa659a2bdf00b8a434568283b76d091362b4c93f6fff42f19a2174a2748aba6f0d8365b174b732104433abfce89104ec21f380f4ec0eb27f0d8178dce7e6f041e76f718c5be059d01cde73cc8ad6d636e0772086a2d067fd18914beb6050de215f2da0c0a19d741b333a228ff65b4c91fae71ce8a314193ecdecd3f58d284569188594291fabb3208a0d5d47eb34367fa53544266d28c6242cd2a66fc3d188eb0bfd744e5683fe133209c12cd10acd29fb08425b087acbe8938c71f789f7be450c44fb028d4df6f3a0becde23f5d60493ecc4565b17c026f44ae8052dacaec3f029bcb73a8a1ba2dbe108286d28348be5648fd114b2df0280abf91f94a2fb61076d104b29d1d89d1f96f9cda6f265846d2bb749e9))))

private theorem closed1_12 : ClosedState 0 238 (0x200000000000000000000000000408004000000014000000000000000001, 0x100000004411d5048400000101400000000000000000) :=
(br 96
(k 9 18 0x2b84092434c26695b74c827db060dc61343b7c37af42fb5356caadc4abb02fb098236e05713541fb089354c9f72c789c37215143d71c785147b08d85102c398714266676bac4210c79d42437254273b45215ea1b1e9da47458f1d10251308ed14bd358763e34530c3aa3fdb7c6c513d04c7a5df50ff63feb7e148501704ba6f8f13abe485233397243a0ec0466c914a283bc93142fd612eab81f350948ac5511105f242b089f60d06cd4bb1fee388e2f7af174760ed4ce22fd1fec07fce28b5f92b7997b02441e0eea2445815ec2619c840d12e21a8038b0f8d426549207868094383f151fbe1b8841e99188ad3e8d0245633351453217e8841edf6e214ff0e6305faad2717c5f17c998c54c37145336eba03d7407ae91cd61a069bcad37f68a43e6e04c49de77f85fbbfd224ba4034728817c88d0ae95d009d2066e18a129217c912060a2c89c571487faba02fb748cd5fe5d67e84effb88a3a70d347b1183c061fb09c5d0788f148b7a3dba63c3feb8d1e7b0d20417e8445e2b21198468f0903e34f66e24a540d1fed1e12449ecbc14494d8c52387facfd0cdec03f7c33d53617c814df28fdfc99d)
(k 9 20 0x66273d87e2717c12f64ab14cfdc3b085e3be7907b2a750ff6b575a151eae4a8e8797296654bd752f4cacd7aa15d68f571a32a3a4fb3d43660e699634590e8dc7a7f27edbe056b1024fdb489fef11386d1ac1477b35c85654a97ae56b8af0e1eb2a55a5bf242e8ad13be35baceb069143ebf910445238dd7f20f114060fcd5305c460307b177e74df115d73ada310ae0306a55e4da362fe44c825643679d1175ea0f4a82674650786db45e8d7bd688df200a55ac3200cc82564fc03078127f3b9a2c90e713850fe2f217e456158120fb596d0afb589b7ad56099ddfc90eaba6f037e2204b3be1b6d1fe482c9dcd45217e9941eda563ad5d922b87fcb2314ebf1833f99174271f8c4f4b90bc08ab09fef2731fae9481a1f1184cedb93a2ea759f6f30ea0d0195617e9d4edd6ba52138228788c767e75208828edf5d01876376fb0ab87e36b34621a80655e6ea1f80c956a38e8846472680e74240bf412008243e4fb3f068e8ba031482407ccc874620fc314d0e83e47a9341f21d18bff5fc6fdfa43fdb86c456f03c0f91886cda274dcb223448ecea831886c2fdb14c27f6fd22500a376886c7607e1fb029d8dc75468750e330df4514d637aec95644aa2827d9bdc52a7e339dc97b0f6b127ec27d92e4b466f8c1ac0ab57080a47048bc9f6001c339a291f045f392f6cd4192a2392512248491674366206aae291a4417be4e6ae9ee7b9b446375baead4242083f24844588e82ba208680c0f2183e902fdad5ce6d71e48851dd056a1b4ff68e05c9016745f2497b5ba0c69e96f13))

private theorem closed1_13 : ClosedState 0 238 (0x200000000000000000000010000408004000000050000000000000000001, 0x100000004411d5048400000105400000000000000000) :=
(br 88
(k 7 15 0x6b69109baac1b2ec28d4b10507f2692b15c7923358473706ae8ba1bb5858337309592ac012c83522856d0421719a4414365711c793f6b602fe86f0bdeb25bd12d02959734885919b6a3c9fb5b1340a0b27ec5d470105fa0b42824dc5b021743603522dab6f2388cc2b81cdd22ba2d0484ab6b332108b269164d20223975d3321a23f602428a5029911825746b0b379d)
(br 56
(k 7 12 0x790fd0a2fb0488a4776a7c3f2333719a22b004fc37048cc5616048fca41f8cc524a0b6d11c463705aefb8422e9f8233f25830371488c16f2cd1742ff78c199b8c4fd9d1b40dc1a09d15936a0c8f3683556834c908ae362b53e9)
(k 9 18 0xc68b06cce642f6442c0185b14cc049a44510c284c2c464117c151fe13cc8451bd6cccad653616cde8ff23ec9233042f12d82b08848fdb7a49203f2cd2333590dc460821f6943a394d6d161291c1a5d1f846008dd4c7e5de904ff37bc494be9102adb680548b688d168fb10ada2345e090a5794ce2c60fd9ae870100ed21febc5324a9fb046422eb699bcc185fd2680b5102c384724a9c189437158d41a0700a3c4745aead418d4c852a23925747f2106d117da3fc26128343fd248a2255fdb0c0d1284c93065fd1ac06379c84826490a4346a158a40457d81916ba23fe3d342386945856c510a502030d1d61a3fe808025d45214525d0485fe17ea3cdc04e881f61fe924ac2d642ea64348bd25a014a45e95085e23f368dc388dcba2683f61fe9fa3fde2069bcbadaaff05faf13483f29fb4a9982fd21ac043205d64cce22088c068b8a40216a20081fabb46906514285fe17eae826166e1c43fd6aa0d64debb4d97514713781f633992d9d04500bc88eba091144209370fcda0093f203c1044123f00a7cccd24a0249235358fe415f7d6894b4690dde4331680d745715938063728b5837511f8d5821216b2128040d01fec60123c92a25fd048a69a0b08e5abd118a4bd14808462d5d0ccd22557047009ffcb44a06b208d1e6d2508c16114cd5c06b22cc38460383795b05fd0113ec6eb6a3c47afacaed148fab04a83051a868f2d12c86c7e3c9a574dfa42a564cc330cc04341746a0166ac9991e5a8a5d88d1ea2338fc6b1182574dc35aa4a40df458acd79168062dd5330b9df7)))

private theorem closed1_14 : ClosedState 0 238 (0x200000000000000000000000000408004000000050000000000000000001, 0x100000104411d5048400000105400000000000000000) :=
(br 160
(br 112
(k 7 15 0x1b9dc5e14a88d2792ccc81b349e41332172897e7c0b42e19af4bac9fc1d93ec4aae091dc7217ab8e9a80baa514afb0cb7c16169bac8ae053cad8a9209b56524758344eb29917ab2d2760204d360a06c78026e1b8028ff0b9d03320b7c76370c8485a192b808665f208dc4437bd590b4336113fddf325e97a635717cae0285695d)
(br 88
(k 7 12 0x2d4c85bde02443de024b26a118186e0d5d3c47f3d2da018eb6107e59aba034940ae96d00c5a0d2ec799b62b62e804010ec282d92b49a83a2903b581411d0ff3183e58665e4044cc0c6ae94c866e935a6404330680c5ab619849323316aece88f78975eab2430b)
(k 9 17 0x3ec327e47e99005e40dc0ff3acfb946310de9f81701a38a41a73415d1747e5a92872213a9742ea39ee683e051f8584882055581b1f82fd556056110beaab1155682ba6685d5903a5de44bbcbf9a894050486b051fe86ad81deb56d645b5dbf9e46e83f987708483f5905bd136ac93f6b4940114c6a1d1d6122701592d87ef216dfde2928ff1752a6d1286d091fc8bec6b118958a1b2d8025f13ec1a3ed20fc42b2692d9e4f52c83704a99f8b6637961992b5e2628fdc42703407ba5b594b8f2590bedb417da4867710fde4b268f8cc9a47fa3bf45d046ba3b3ffbc4c2f50a60fc9c5fc4ff78ada3fc4711d843fd78876d2da1b414ea3f208ed260fa401048d4ba9f4aad409082af5a251fc80e5d12ad50c3b40701510253e077607c041e80938d4ba4f80a47570304c131ba88ae213509590b0527aa888e3e238a504345d1483e61947bc440c13128baf10ff4cc0406acb0adba4b46b0ff4b6084165fd14c347e5ff046412d91c0734b5114d6851b88d057423358cd0b2ea38ba6e06028d5860d238571bf99c85ce663004460d2e80c6e22f277b3410835e42fb1e7bd1c2137034060b320825b1f80af82f91d1487e3fd022170ea988eb56a8feec1d14802ae0241482064fd0be60c3716c0a37830ff44ff99e9082371d2f802ae6d998051a8684585138a41a2c8acbea20cd647c040d289ac0c2c028680c20814bfa2881434ad06b628803521d4780211059b8d41d288522888818a60b57ad4046b76120df0c375147ae80ac1992d9d)))
(br 108
(k 6 10 0x415b5d82307e5168ff368de740f9bd1fe1d974b6da11a2c1a1736cebc98a1b86c8e256d09feb606c428e4281f6e35b2b0212b96d8a0f971bccc82f8acaeba7a8dcbe02dac59ddf)
(br 88
(k 7 14 0x1e5ac3618b7af50bb5b34ba5ecdce802230190a6527e4169966ae839a6d7417de007a3deb52500cbb9bba71815ec128693e349cc43ba025d11fa0d1aac4bae305fe0d3d8155ae36159044121d1e89402fe2183ad807cb0a1c0e1fea6cb46923f40677b6a6c4fdbd89b57dae8da4fda6c7fa2e8b6462dab40a992be3047abf1177142e85f2d3379a26d327bc52d9d33)
(br 96
(k 8 15 0x2eb886e85ad2f4bede254c61be57a09715daccea5c732051a570ea749cc73235522132ea3c6eb2c501482389d9256c029ec92068dcbbba535915858a6165bb82130d2e90c16870718453124de862fb0f49f31884de1a1c70db6ba30ce6dd3d597b9910fba1f5682e54032e81fe8997fc032eee88ae25b0422ff80a7cde3a029cc12491744609c14d8020d2eee8425d01b895806b52e81f62eeec184d716ebd800ab5658d0e4398cac160911a980f92d82fbc1999d33)
(br 56
(k 6 15 0x7e0327ec0a237882347f83f6215740a216d06ac89b23f49fb9d3682c0082dfc209e8d41c619ce76b45d368f4365b11c3d5b61990fe0c9fb43806bff790165bf14d93f79ae353)
(br 140
(k 9 21 0x8a91459d47acc9fa6c78a166422c7e8aba0101bc90834b3a7ef47a4d0b048be851ff41fae9a2e30127ec4fdc7a28827a004b2421fa3d5fb56106f46a09008fcad6c22af974428fd16236f018155f60e8149fb4d8f4571e22d7c12d11082c7e1302a3ce86f4b95c02378350da41750e261f1e94f55de17d8193d6a9b43e389fdde6f17d97fc716ae680d371ff1823d14ee2215fef2722e3b07d0241571059a0dbd1e4dda40fc9e492408fcde855d1acaac8379742dd641571151e3724a1414cd0b9bc452eaac1f011babb4ce8de00ade499d34b35666c61369569fb068c24fd834e6f20850a57635e8dc0ab2175a29b62a7ec8a8b13f61a3702ce9220d1ea140aeb32f615fe09f67b3214bafd4461e9dae97a4704d8d4c1e81f90be59bea8271804ba198b0ecc20d359e4dc3b0500a1f9497b08a57d9bc0af610974170d0ec8a47631ea1423839ec7c06b9664a5e5b43791cffe371180657c8dcd6235d38c2273408811ffc57eaab210488c0905530dc4c87e4f29fb24a2c2e24a6415ec47358af91b9ac46ba318f41fb3500c7c033597c0a2f91809eca62e91f7c67e00c1a3fe95f25d3585c0af2db3b063c43edacd25)
(k 8 17 0x105021d2b85f14805b2ae5b9d4a8ba5f1588d995ead80c8095d022891fe16215f9d1d82b2cad8dfb2bed1a39f58e65f212db8c7fd9d3acdf936c5c1a99ea85268aee22b874f4797aaf58c8d3895c92b60985c0a854d88b1bf18ee3d17d87f37834be02f2bb00ff07d95cf2204f4c6e2bb11591c46f228ee6e7a4db8c92c7333a0022e195c874ae0d6f4321d3d15c1fb850a90c80af6b4e2c6b32a394923b30e18ae1ffc3a5727f8ede47fd09c2e5e99d1e6f318e55cbd2bc086a3ab2bb084ba15fa85cd19102015eae83a29409751abd07e5ac2c06b353f6b65e8348201379751422884b62f011341faf20593f620865755c5daf53f60b2295c5d79379d697b)))))))

private theorem closed1_15 : ClosedState 0 238 (0x200000000000000000000000000408004000004010000000000000000001, 0x100000004411d5048400000145400000000000000000) :=
(br 92
(k 6 12 0x66ef9e46f998c6740ed215c85df03b041feb040714a2523aa6bb087c75c287d1ff06f34a4396257e89135bd7ad56d3bec1c9)
(br 156
(k 8 17 0x19873511cc043a26a3c3e3fc29cc5f6d17b5892239db8745717e40383f2208345f736e7536082fb07e583def72e18482077b0ff427318c2f26b9e5bede64574387430b855239873887fb40eb723d52b7731c535a41d104c207cd58ba0f97504ae8f4899ef89109d6e2399df13f5834a267356e07ec0ab14c86d365b162b66966dbb796268a65360f33dfe31dfa47b9d5c05739dd377a090dfb47b9de3da7339d360fd8375da41f91aa6907e61da2b602b591e05c52acde1bc795c1f114725)
(k 9 22 0x4e9240849d6b17e906641a93675324cb098ac42741b366117eb35c68fdf3841c13a05cd3d9845fa4122cca9894cc510f85197ad0ae071eb89cc5c8395c426f799907a49719d09a2fd71ac4e3e11ef5c0894bc90a5f04cc829c08a42fc83c3d69891e428a47a6b15c2e0723f5e45caac46511c80a5f8517d8bf4c4cedc43924a22533f5ce0c57fb323300fd40aff44bae1a8c40e61837b13f4332ff818e7c1d32f60cc3f22531dd3794c1895c4ff37bbe4ba07c1f96fe68394c574c81ccde44095d7a5d71b341f1888e0c1c811e81d22bd1442fd313beccc268637a8108b34cf7cbd1c93e310729b705155db804cc0d28aac0bfd45562e0e8356f7a5bbc8a247147b492aef600d1c1a451048e209445f23584217eb28aad9faf7062083556032721aab0e99ef807f4648a1d17c8ee0fc90277033d87c8b3608f560cc675a4ad6b81c690d8021148b7cc90a4126a45361a45fb497e4735bc0f9b70e7578c87fa14c057fb0e6e8bfe7134ae43fd9d06437e83f4294d04922295c864510380c7f201ae50a9ad36e62268257e4dee9293ab734805792900aa6912e904a30a05f30e374e2321fece8ce9d03fce635a69ae1fca6da6dcc428935c41f26b492c18d62326c650a1fe96f2242a44319d68b999ae348809e401488c6ac5b8ff446852ada2323199dfa55b)))

private theorem closed1_16 : ClosedState 0 238 (0x200000000000000000000010000408004040000010000000000000000001, 0x100000004411d5048400014145400000000000000000) :=
(br 156
(k 7 16 0x94ba9d74804c2cad64f29d01e1c1f2094d80a8b449041201e3c22172e88cad15825040905c4a8802410ad0e59890886804c84c62b59af6bb980a01dae36055135c887fc8249c711fec8e8b208d88e6423fdc494b46ebdc3403f412232b038a70e992d144872d6fb7)
(br 168
(k 7 16 0x18c0531748721974832ce2167d836412d0e6990394c560a691246205112a231872d064c7d2064ca04521f3bba4660cc533e0c5333ebe03a64da594d84d063f900fd2b7b9ac66120a448268e6d410be0a993b9462c289a80c2fe934933e27048d868821fe687fae90a3365aba1985ab299116820fd925a46d832f899050d8b64477264b506690d6f)
(br 160
(k 8 18 0x670be5607f96ba42e95b89de5387156c32884a0519868d4335d2b630339f13959c8d12fe9842c355e8dfa0143b66fc0cc3afd5c0309174c2011cafc132218ba4162fca6565a574d2fc10958a4e5272b80824e513bb4ee57348a429b50482904df97c440c29af4ee3311c1602231f85fd06929595e7c8f0880411028b4a623319595cd42331d48ab411042c5abab20521a352e8380c01148d4ba2f91dd6e903730020669489c8418d494d20b2e8388d8c1486a446a54808280e13514beba6100abbc9dabf38934820cc0a872954808029ae0ca4661a009a816ba679d)
(k 9 17 0xb51729348ff2ad523ff8575d15c36dee98b990260f917ec2e98514de8f4124826ab215d25fb24a38289ffd7d1ebd05224afd0991fe16b26d9d2275f8fe43507e81b0d092682c0536c8e5fd00c249a0b871982ffcf91c4a0bfa06857487e0d4536cad3a54dce7c5e8ccda23e54d8582ce0fd2f4be570148e9b12c68270545894343f84d1c7e063f903f6ab42ba48a9a0686a2b050901ada16b21f87d16e91b582dd19834c39f5a86b0becfedff71053041a8a0181f21fe8342e74c42fa28071201b586f594395d84da910f30a289ac8a190bec4c17fb6a98c4454886ff187ad6479158c4cf0e6682cda059ffc42bed1c7ff24f5af83174ac8f8a60b66de80049fa166f13789b4e9319d0a4566f090500905e90586d792908e0fc988f874b0a389868d55136834be02b7915d2217c41f96684c0d0b11843d2a6820248e62413f1a427fba5ce6f78b68fc960c272699c1380c32c630c9c0fddb18d9c9a562685fa098580c0fd9349c4d673136cbff0c81fea900817e8997ec9a0b9f09d0a23a349a052b04c1c47066d89c3914d3eef1c97f4165613bbca667a927cce07e807e89d8caedb530101a51834d8368b3135a68961c459040aafd17614031f05fa8b07e46277ec388224a2c82de891880d1e5d6fc81a3794c669a0913ff545fb104412b22c52490d0847fb1887fa1197f41a470303482de2623c930a5d11852334791e16628b0a4a6130d084d629916159124018142c922345904bfa1fec921a6f026290d1882e4918c1cd87124869779c7119b44a2e7999d2d))))

private theorem closed1_17 : ClosedState 0 238 (0x200000000000000000000010000408004000000010000000000000000001, 0x100000004411d5048440014145400000000000000000) :=
(br 162
(k 9 23 0x7e57608eec1fb4501ec3029ffc6b3fda2cee2ff00a3fd9dcd6626fb73c817f87e43fd228460313ec17c04068e1feabfc62b733833f0ff60f2f86e066317c2eae388ffa333698858de028067e0b310c416d612198d67ff08cdc5e422eabc5f17c233791fe8b3683fcc8ed90b9ad75a41709ab6dc15a0a52bf011a988438099c6d694aadde40fd80d7a63126e82ff016d5d62bc4988484545b4e6f48198b1d20623068640fd149b9ac6a0500186b3f4cc07e99c6a5e02972db1915cdc572f0121019234095c422f97878330f018694413ec0dce1980407cca87a0c2912a1ee914f1848e914b8d168507c8bfcdc331162c8e149bcdae867596d8bc0d178080bf43c478a9b0955928805361fb6ba0988c0d2e97c3c07e80cdc249b3189014819b944354693ec1f229449ffaa0049fba24585fe09f62fe8bd27e989ffc7fb1312a333ff8d67fbb51441a2768a4e2859698a797380280ebd6f06310846a370687afe5a21bb0631370c431af079bc15b6c4570cc4717c663745189ac2c1bab8ccd7121990808d635b342c0c310d1745d01f6afc572f808051714d480a3167e9024c6bd042988346e165214b3818066a0cc343c0510aa55e27010e26e0b5d2df73a4ce0102702acb3f422b88099554ac8a902ac8643c019927e8e3ee4a91402165ab1c9)
(br 156
(k 8 14 0x61098fc5623fc1e990c3320f3fbcd880511b68fc17d87db8b3ee2486d993f84c1e3a41e1324e681f622b3f536f00167fa2814454fa08828e588c6c32ba1de456590c6b55ee09f908133880caef23f1b020ac9f8b84928562a4240e275926c0245874a837eb389c672049a4f226b89c362343848c2d6a61bab50fee1392b0e084bff4397f49a950852a875c84a9bdc3cb457c8ffe6f26af4010c9be1c5fb0ffebd23fd645e0272b5943e6fb85f64298a1308a37130fb17545102bad222fb05f6f7275906c82d701807aa565ab10b)
(br 92
(k 7 15 0x19cba2eed81252244914d7bb6c4d1ec52e8a45d19b3b18661175a3c5103f4350044c159cbd2b944247c3501842ba4e018acffd0242fe80c4ff21d50ce0de22fb04e0927e8c47580976b413a7e0cba26975c7143593b953e67130ac5d02a88340c0300a7cba2b144565fff787)
(k 9 22 0x28d0781e1187c82336d0990807f89fb7a17318d447032bc265f788bff5a1483fd8987ed51212625e8062b0683c13759dc3e0f6d15c567e421088e0f1ab68fc27dc21048dc35048b95c462381e88ffd0bfc6213acaec17f9640f5309db806c31afb8f10f7381eb23c43c089041a4708e64d6ba6ae286e1eb2115ce0d1b886641e1ffb1098261b8fe590fb1b70035923fc36c2e7788ba1e3f97777dde4610981eb20bfcc201faeb0bfc9aba08c06074a9be2ac8acc50fb118629595d81e5d3bf5e7df440471a012713ec06625d01c59448784f349525d2a0f0bec3fd66ae80f9189afb96ed71562135a25748a2322516026289f65d375303cc60cfc0c6dfc57611da4a639db82bb1758be1a80eddd40383c6ff692559004e62547ebdc84164ca532731167dc053a81e4225833f1d459788947583218900f1180c2e475f5915817e9b8ac1f6e04fb07ea62ff5f449d5660c5f78fb8563fd5d00dee1fe8844db4189b86c99018688e6a6f01e59b10d7df440f0ae3c0f119d60c088ac1eb2f11bc1e1b6e00514f7acda85e1101c4988051b8a5641fee08c8e37310c447e26f136d0dc4a050449fc5caeb7530f6e88d741935379f84f48314ca546a4fd03ec3190bf81a8b75866199b9241fe47ff6289c4c925642b22c83617e98836560d4343c218db73a42fd8bc4a42026593910dbba4e7030276e591181a1e6a13121744e210f03c15848841f376f7116568f1b86b031a804076147f7817eb148e8522884dc1aba2889f6851de1747835340e4212a2c290b868d426d42886905240f23b14421306a031311975360d4bbde250f098959d12d))))

private theorem closed1_18 : ClosedState 0 238 (0x200000000000000000000000000408004010000010000000000000000001, 0x100000104411d5048400004145400000000000000000) :=
(br 156
(k 9 17 0xc22c80219e910d2a1304c7692e30f159f8478b2088e120f198420b3a2541e6919a68669122de86609028bce30e160ec1e7e6d0d899d5085333a0fe905a6ec4e74da5421f50dc7a3b570bf6e71dde91e214c84936da3fa742fd9b66c6d59531043a91fe33cd177d47ff2984d43a5ff9a66984ffe43fa8427522deb48588a1d0afb452b874ff60d9647e1fb06a380fcbac6685411f81416da26f64aa641ff1d9fcb27926d32595311cb22603fac12b1235227904ac46cf6da09ac59ae9108e33a885d2ae810f4c9f99a676e19cb274ccb0af50e9b10e7f7119820a745f23f71b8936a6b2990ae3302b0a1c3b2ef6179dc43e505447728824f61a0d92516af6e2890516133691c4ff21d162f5e8b7d743a7e7b4e6d223d8441e92b5b0146e950b91d1e07f4271901f622958113e0fedd99d2b7a1e8dd2a1e8dfb4ebae2ba542e270910c8ff03e471d74a895329b91fe208dc8ffbb9b3bf4262d45f22f1e8dc87f56d692505fa37e4dcb571f38df9438cd84261086e820688857db9cc386ae8e1db0a275746824455e824df9530bf66605f65fb618f1162fd05f217ed863c252c84c44428141ae7492b0a2c2e75b84d056c872140a7b67e83fd14c8ff24cdacb9c2e83ec46657495893333a17442a6330bf4bf90f2d)
(k 9 20 0x125ec2b9c4865924cc9a44903f3c2697b331a4ad62b6439949211d5a3f953d85f24929a0c7b17fc7e53cd118626d0294c1e8a115ed063720c020a0311909987fb26a54bf9328238bfc8abd0b1190e07ff5f5ee6859960d4c4aea9884722e6b0492530848a82bd06bdb4823bd814cd0e83152333de6b8cf2d22b8ccac05b15b9d17a5f4cb55648604d7b9d0e73ceb84594189817ea0d242fb0bf2c207c83c099056d7fc2186157f2a16dc47129a0d243939d24a60911a1cac299901a375d0f15af6e709cace999681195c42be5b4ccea5476159d4be15a084cc223cc83c1087fc4767ea641e5b36c18ed4fa40f52664be03ec5fe98582a914ccb850e137b369a466028dc7e0f052d23f04a6486e103c0485fbcecfd368a60d63d20e613ce5fca6413738dd32f65a1ccb4d2673a149ecae2ba3853398a5e492e903452bd699914436570297d7a0d26d3a7a2d335b046513f41834ee3731b7))

private theorem closed1_19 : ClosedState 0 238 (0x200000000000000000000000000408004000000410000000000000000001, 0x100000104411d5048410004145400000000000000000) :=
(br 92
(k 6 14 0x11c2f92c94d0629924b20f333dcc52a0f6d64507c89fe9508af627f847e8bf6517103ec0e30bdd67352b825e8bbee1e17d99a632bc9)
(br 156
(k 8 19 0x15fa470da6477019741f903f61bc503f65d088ff6bd2fd83a174afb039d86d3a7745a285d0715fa021e0599e917447cd06cbacde3108052552e092bebb143c4699e9b700a3b55bd45f62ac2fb3b1b814373205c028a050383889d0b166d3091fe8a15d022257e8048ff470e83323fe2cf5643626f60e81cf12c9ac8f2a11f020709a284e8ebd0287c3d1146e1fb5e8143e4fb712501227df08369d22898190b8149f7d212bd8ea3d92ba4442307ba422ba1147a9971298ec3b12b742fbe915856662f90071981f68a4a050d88c7612a640bd20384c66ba2487da81993ec941e992c8b2993dae8673a16532677a0228a24f09856e59132b63f703f6468f89c813183617e9155fa5fc84584177681ca299711282fb092bb3225f707def6e27d6e712bf44fff72b5b16eb625b1)
(k 9 18 0x318a543d9e45227668ec6603ee8d0f2e10f2b208a916311cc8ad4c620206c839a47f8ad74cc4a0c44907e4ac4a6615d69c7dc0384c0c7960974ccf76eb617eaeb6210486b028485c224527d83b8309fe573f964521e091e8b229370571493fd0cf25904ccae827592d84c1388565d6132293ec2ca0a15740b66253db13ec7229aba1852b21367d8080d8a46b27d808499ce11b82903878ded50a3582476992ca0aeca97a216ca04b6209e81910deb99da29138ae273d398ae9b2a5e840b1536543c0e0189dda8108934f4410b8a41bc1c096dcd7407d9cc190d96cc45704fb9a8590f1882b8c8a436231d938374d5d0ddce563437458ee8b138dd2aae1bc086e8b092f4b6523154cb62bca9044d2f88836372094ae8ba3d118c412773508462272ec6ccdbf483d8091fe2b5b974cd060d5c4ba0a4dcb60503d4e0fa44bc60ae8e23028197b1a14af51a091a9ddac09fb839a31062065d2f86d0fd97d836e028dd822f924805ac421dcc4f54591657d8fc18bfc3d60d9abed153331ac5332a296e8d2ea3bd99a034696ebab61c4827a4d0c4533b8443c6a412d81604110b8d4248b1b9040a52014a46b33d2334cc0f02f4807c9b53267df480a372fead404b73cb34b699044111eab86e522b8090a2fd2ba17faba790086fc95814b39a2498e0982592e914b6997bf79d)))

private theorem closed1_20 : ClosedState 0 238 (0x200000000000000000000000000408004000100010000000000000000001, 0x100000104411d5048410004545400000000000000000) :=
(br 66
(br 156
(k 9 18 0x70b8043a4fd0f4a2910eb740e73953941f1e84a7d842be4ba17de88dd0e2a52a3742e09449282138043a87288dc141b95fb2a06182c35219254dc7c8b02a448a7a8f4126e3fa9eaac887fad4c60e3b4d6e22f16977ad7a01d140a8e399148e2d1d0d21157c91c5f94f93e11191ac57c9ad23aa7ff0b4bd85ec410ea6ae120844ff60f5aceb7a1f2a477f80fb13c6b588a755dd508ad65d23a3fc47358a24fb14502475d21d87d46b5a89a7108c3e58a055d8362122817554f342f26b74c208a0587731e838028495e1c5d22008dc3247488e877abe1ccd821fccccd43808e99a4f8c8dd5c113f9752567dce10ff861f16d24e6e11ebc2070650ff48ace68b7dcac075780757c91d743509dea5d27e82e1daf871588523aeaa495619cc646b2e8740209204ae1d1987530f)
(k 9 17 0xc4d51a8451a8fffab072a17c9242e8a61c9227e8af3495334922fabfd0e2b4028a17f9755c5dbd7b1ec6e4a811c3f24ff1997fc0c40a4b556a2e796b2298b485e8c4fe596b228694943ae8bd76a1eecf26a1745ff498d7b41a546902967354c390723d87cd3f87a28aea7c5daf0f2bae27f0176edd9e45ff87597b18d7a620d7e662923345fe6b418926207ee249848738fbb046923fc2b249848618565ffdce117e4c4cd06b60298b1fff558a628d4bbc21aaa51fa49332744227d8bfa27c47ef5fe0c2bac312da3f4917a8c5244911fa49515d0121d17c856921820a5b17c92404e25d35014895daf4acc13d47a5b628be61c9262ac81fb87b2c8c54c5d0009fde22f91ec3dd8ccba3124a1fb83804dd842a91bac96cef3517d7437024f40fdc028dd061e8070c371f18a1d64191b80ff211a97784f707336115a352e889358dca235091157407ee7159952d))
(k 9 18 0x125e2716f9e467ebac3647e80a5704402fe8761f71581c0623d57f70fe62530fcb08ec0d95fadbbe66228846d591743a004afd0da245fa353b8afd810d037d63b91042050bfa9102834122b57eb0d5ef8da0fc90a510f8c2360f94516c40bf48a1f0db095fa0f90ff4450ea44ae511ca0961ab591b46136aca74365647ffbe48ab1590d87342ca5c9c36955db84108485f6318ae9f2e8e75ec206404765d579271564b6531fd3e012ed698b2a164f4360e661781c31291d82f91d88403848853f822d4922f931bb25dba31330042200a5d4dba310ea2175a4424ba048853e85c118ddab5a2c214c9f3b335d83eeb1089c0fb1e848ac35488ac4e291d0a466355ec76c59f104a2751741a01290e42257289e84852952e55fa11174833b1884714564f0e02fdf147fb14a22b084f61f42dde8878a561746b564af688b22bc52fead19988420978c1b0adfb83fd8be42968a48065d2980a7ff23f492953316beef73a1b90a490bf5c3e224e28af92095fa1045fb23fcd6b243eb3add43a8ffe2fd13ef1704270f84fb8f00382745024fb5923f48168c2b0ea8afd0d4a26342f581a451eba8592702e2976f709c3f8201f443e17e86c27298ce158445c5d587085829701febc1489d6b2c2495b22c5f62bc92d))

private theorem closed1_21 : ClosedState 0 238 (0x200000000000000000000000000408004000010010000000000000000001, 0x100000104411d5048410104545400000000000000000) :=
(br 156
(k 9 18 0x165c2129841f20af0d8a650b38b63d20d8241e9b3303d36d270a7c1227c12b2712df70ce09c52ff8d6b507c840a2b0d81f210da38753b81c0a0627da7e4408741d5b9a9084a0d078d805592ba3cb703edc5621275b14ea6199fe8f17eae84a1d2c83fdc4099c6a42094d4364e12ac43c5906c465617d83c24159bf217ef59d4d6bbdfd2da02fd47fcd81f208936ae20a6da207c87ed1f8a102eb47f7b556536996118ae21a47a85c56b23c6e4087c451c95ed9a06e3d3b62a6c2c969b4d6baf616532c57b4d8ba1b35b68c53697fcf62d57085dc562e8ecd6479dc569f9b7333bf435b6b4ac78c373588fde3011d110f151c5fb66b55a4c22e80143990014399d108fd77ebc43c0e8041d35214f8d208ec9ad75b44d3a8bc9c890d9b5a2c3d2f23680ad10d759dd562e8642e069adae57d83f22302f5aafa4f69b17444fa9dfed5478343e4fb7184ef66290ecfd6e925a3360f2d9d0142e6b48a044e1d81536417a8bcae2bbd05cf63602b986b13bb8843620884d6fff1a2ee9d1586c36bb86c428332358284e1b810d0560d9b104364dbafd4690d86a44cd741f0286cd63881f2492d8d093360600a5f93b8afc42fd05fa1d12fa86a033b8695fbd235814d70d8244e1f028689b2bf43419bffc5fd2fcfa9aa3b4787e41088e64b7069a87cb1052b05cee8f7af48332fd9d22fe826247723f5d3621dc82fff17f7d40949ab615b)
(br 162
(k 8 13 0x19744e6b6d66b1471bacda42ab138c404290bfc7935b6817e82431f16dad08c63c36e78852028bf5c60d314c80d1eae804cc0d7191a7fc9ac1a623300c020d2efab485f97fc66d2348cc346903469024139835c6bb36b601583e7bce299e9c54d924b6046ba21028c623992ce2899b907fdb659478ba0d01a3c243c495b332d031f107b6b3447029c4638a0acc466068232fe829745fa0088c62039b5b0d41a0508dd20d99689ec0fed9644cb3f424b7361eccda219b886aba5bd52df7)
(k 9 17 0x62b8cc82b8341eba0e215f813aef793ebd398892b090d86b5d0db083b6f483d8ac5a3107014a407810d0acc2ba035b0275710effa4817090c573b924c5d25d0469241749e4ba3b0fcad8da259b062f63083d125d36f48448c51a03779b3bf56c7499cbe0316c04bfa27d9845b5d0be25e92d93ab83827224428e0f6d1751a17f532c2b656d26e8839a0d0095bae068bbaed2071baf62b0d884d7309ed8aba5f98d5a025a8704ff06b48241840f91da3c92e3d77b2d15a710d41a5d69d703ad90a42ad9946a56b231565fc10b68827f2687fa2c93e218102868d44ca44bfebab60855ead613db157e5bc2629840d158471e770d504488c41a0fd01fa86088e41a569f695bb7332144e138ac66189ac1f0a0209f6f60319884d4210d1ee643480cbfa0d4c8290d42bb48caff51e62c2668941a12bfadc03008c2851b314c95ad822270d884ae08904294d5d0dac509de7cc0433874be025d850fe0e1d0ba0f69388fe8e315716f7e7103849a859046074318bc8bb8a0f07ccc9124798b756fa49b62aed6e0a46606014d11c4225570f6b7748cf14b6024aee21599b166cd41a97476d12cba56e5bf19905fa730189f70a165243c0d1aa3c354c8cd656e5de8932b6c25a3696c44887a466ee006ce2700ad959d227d80c109d495d22d015705f7)))

private theorem closed1_22 : ClosedState 0 238 (0x200000000000000000000000000408014000000010000000000000000001, 0x100000104411d5048410114545400000000000000000) :=
(br 162
(k 7 16 0x59a8dc118898356e2d363dc9f614dda6429648cd321a4503e5d73914e3062e84e29c52dcc8ca7106824921d598b2d00466c904e291984d24ca7b94d140d1d5b9021d19a5724b462314af914975155d1c334a91c33092a25a452d80847144ee9fb72917626291d0a4cc34990e2262d5da154e341f2ca652a43ade4828295b8951f32ac96e33992d37)
(br 68
(k 7 17 0x1b30cd80d18db60daf339900d050dc7810ccd788936331da0fb9eee768f09e22e834c61f33778ff5a06e887add03aeda2955687a8568fb81585641b73b143fe90e64995901f099b1e9fd1b760495eb6dc5ffaec1b0f97fe59b707a862101a1d432ffc033620acfb8a90c809741a6626198142dcd42ebd0e8a4a23b7747a2c0a5b8b60c349703564d2028d5b)
(br 156
(br 102
(k 8 17 0x4523e5a434eb81c1f9c111c57e8445fb9b6aa6445050667ab9d33aeafd478462d84015143a3e272f422f5aaf0451304e617eebc5b49d9c2790673699ef1297e46d1e40ae33b0d822c591c120557e88a511dcf845854c8522869c141224af917a646c1b21d4c30a9ccc58946d17cf88d25ff9649a2fcb5c12368665f9039d857ed3f8be5c444a3d140e99d162cd63b01fa91228280a254714c87690ca644a711b8d0193583f41cc23b0ec66254698436a223c1fa0a028e8a28f359842212459b437eb081207970dcc8684e1b0bf204d440a3486e64341c0506d46043b57b7)
(br 84
(k 8 18 0x771fec02696d4586d9a2f43e7fb42b351eae1d0e207e78d0021727f88d810e95c03da734d17ae25733a1c0fda041c10b88b8879f33811c5cd27d952cd01026ef1bea1fed0a05f2e2658b66ba95ee70becc51304c13c523ec9f613ec0bd4a641d7a0947b28a22f872b922514cc6873f1bc426ca17c83e3d09e081f200e22018711fe2fd83516c11373eb801071784407650f97e48d038a2051fed170f8bde5a2d5c30e0380a4e85711e8dc668b874650101cdda5ac2b9ffdd6c10c804650d87cdc3186cd24d411c47d022240e6a3885374591eae5a8e81c2f55ad2873bc766cb20727d9520206f83367f21ccee72fc8ff8a01d1fa13ef15c4b4851eb583a73936d1c5692040ee21b4795)
(k 9 19 0x5d94d1fa1ba1c53d521c8a029be5d5641b9d514ae7702cc8138702607871d87cff5e07f4850fb96a43d191141d22e22251c46e1a3c8f394130e2fc80e8be61c2fb0ff9fd4c6d0a135c43a011f9b02fb0d47dc426611d9ccc1038071f428f502e3760f97405fb8fc12eb8cdb8c03e48b1b99f7b091eca2ba06dc478848bde77ae066012b8752a8a7f3d1080e0c8e9d49c270e8846f939b1a9ac8008e2728a13004e60de6fdc9b2741073148f228df0427d91402008bf4050d6280e1322a547ab2a63a23e6e34b51b9832ae1098a2591b8f5c4474787a6e59535708e850bfa05758afb0bf6145f736af335ff8318d41f736591d817d9bf336e211fe47d88fb879b1d8876138b8d67bc1f0391fe3b1e8750d8f424090e81e7fbeec0090cce07c16a8ec0ecf847cdcabddc23bef6a9c45f60e8041ee08bce33f0e5f92d41fb0cc3310a19cc5fa19ea91fe1088e41029fecdf99bc5022573a874fe7a17944021e8eb180e4791474410cab9384e47e91e050bec1127d8423fde29866e1d4e5c630f6044e1098c45a5d0a661d3d1382e07359444ec28a1b9c4ba009e8ba4eae076ebce3fea6c85736880f8a83325a69)))
(k 9 18 0x7e8d4ba8713e26adb71856e3186476b70a2c3751bfa83795d109d6f0a5b89ae851028343ee2615b9a87a27064c2533301592dcbff4bb142e9c45ff7194c26f1593356a5784048da0cb22251e291da88092948b99643e37b7bb024c67318ce6db38831a9b0a6ce21a660e89cc64a86138b8ced2add3d3359314763894eeede641b418c45359609fc139d8a26d1d84cb36e3657a1c9aa7edc1f9692deb4344706a2c1cb84ec26f21b010cd5aaac8ed20517f5e2765ca2c2d350286984cc0d5bf6e30d0aed31a1e86c476927f88d1dc4ff0d3b0cd64860a5a4376e0e0523d3b0d73995b1e46d4580117cfab341a8be59ae27abbc3571471b8aff0dc06556494450491eeb09a896f32389a4bf04a98fe1f95bad894b7048ecb2330287b32264ed0eb734ad8967c43a9864228ec1dc422348b4313483f21a255b0b59a79064765b570cce6994a8e81f474884ac8ae5b18db9a819bfad88e2ed5b36333096ea49537176572519b6ac82934adaaceacd3b0106173faa15d4593a9b86cb7995df7))))

private theorem closed1_23 : ClosedState 0 238 (0x200000000000000000000000000408004000000010000000000000000001, 0x100000104411d5058410114545400000000000000000) :=
(br 162
(br 156
(k 8 18 0x79022b079b90412158255fe105148e210483e64b603f4120f4a82a1c10a25040a0fcde91241e876683a02b343c2f3c9c667a7dc46e2b9c530c804548286512cfd0ecd8c62bf49c466561185f2e93151e87c805412983f5ea6f9074aef5028f9342b19e1ac8052b00945246eeb945d2ba0bc14d606ae93841d500b84220ad040712b52e9445fc87ca29b5a829dae72e8a2461f37090143a28a491a032e80ae7492b5b00b16231ad1a6e897a91a57298ac66ba02974d6f5270dcb233951448b3593b5c892fe414243c02835240527f837c93ed861ee301fd20d24807169b5d04661f4e290424415b992d)
(k 9 17 0x55c212308e2307aecc882b60424757114b6890101a083c1b9b48e0f5d0dd12212d91e042f86574065b57158760d4c019156cc45d2096c46018293221370bd5d174061a1e412d8146b089bc08415d290991c5ad022f0511af4ae8b5b3146db80475f26e6a0ae8c41a0c434156c1e83331fc1a0bfd721e890812b89a2d6cc4428d08b0123f46b87835761cb622c5fb1140884b64598db85f05289041ec5490221e03e2d0a6db3f4de54ccb4376b8065d3d1a82d178d47a1a5d175866e56205740fd034f40d0c958d43cd919576a4290a42eba354d03dd6e77181b6a5b0a40c5b324486e054496c1e06339a988438c8f6dc2e15d12211441fb544b3f4b47a0600a8923f61cb4b6cd010a25aba098060b62c1abab5b70f046b60316a982d2ea0846010508d1cd4cc245e8d42fd23300d1c36ae9641a54844521128a475d108020d01b74b2b7061191c5d0680de2b62199e9410af01e90749c556526700988191e8374804345eb674802cd748bd6e2456ad889312f9c41fd2109980098ad884bde96b004e21d2022f522f0cca4e424140a422395e8750eb6e90d13831399485c2b33031325b28875041e5a96c5e3523a3c0389050908e429928ad474924856a0a17a081ab602048ccc59923ae968078095c065fe95b8cc29067c95cb466223988ca40c2d0bfc04245584453d2618e957008a57f25a19ba5cd7417c83a01b53137f7))
(br 52
(k 9 21 0x354c53080e01792d86e641b3c85f67fe878ac1044dd7d2384e14127e9c8532b1231603af49a814117abf44a00af42b6db385e1291039b90e510fb5c5733eca4444138f85e2b4107cca25098260f9dde12104e5119c2527f18d0246ee913868252b03245d6c2256444a090f1b0c509a451f24222f046e8f74bac24765d94f9c1b9086eeb099b0941a09018dda85ac08bfa42b97380e0081e4412a23b08c2b2bec778a17e81ae88f491284fd1f06c2fd030c27627e94c010bcc8465682b65a3683d2a631e4b7ce009f14a87c7f221bb3fb24b679350f35f4106cb64b0a568ba5b595d97e1b2dab40c1ec93ccc8be47f85f609fa950f35428061f068b64fd25315c4c56a96e647fa02fd229bae859098909286362b0b35a7157174e91089c1c273a574e2ae789c4e920cc88f432c9a848fe4077865fd094294495ad12f786e15d6894278709c560971564ef245708e76872b1283f2b65ab1f70a2c203fd210821f0ff40251213b5886d2a4a04677e9d83f271410d85d1059dfd3256255b4dfbb8ccc993883d3b7089fe8208fd0f32904866109f4e49921b2d9842612b242521b54b7ce1743a29176650584248d8784fa7df34649d8792d9281f29b309242695f769)
(br 156
(k 9 16 0xd65971dbac42b2c5845ec7e088a61008c251050f8d8360143692791148e0f904fb86a2c590677f4b95dba64511443a2b0db0d8a0ad8594b8f88cec1b4ec121b07c96c941b2ee6932d5098e7377a80a1a1b6d0361ab6024341a89ae87802964569f96d1756c2b3c87bbcd5c5b108ab60ff80a22ad91feb2652fe4218380402a2ad8666410a083f656008ba8f590487a98e200e9f9430f0becb211c4a1f95b094923748a250fc89fab61ac0e890d96c95e403cb9654c1f3ee0071e80574c3320d664d21ff09a1d4f37a4e311b371e44a14364a0d64e9f03f4bfa091782856094c892192b835022fd0315c8706c7c58ae19066a28d8f1fec0e0108f21049981c061a28804447c23f4875e87c4209eb07efd4094c8ac9f4ca39ccffe8f13e6619844eb175161144638718c5fd409d8ac042b408afd01144440c63074023e1b0740e01270d412d)
(br 102
(k 9 17 0x6bae649911e779f0486d6801484470d83f6121a3d45974068f60d041c1e80c6183410a4151733d20ef85324789417dcc81e7c4d15808d4ba2b532c262cd589e4570385f078b7085115e6a08ae2b1ccbabd4128934047f184141e914ba63594d8ac31b09748b32826a0986cc21aa60e5440a5d01c9ab7ed362161459740518835e45b1e0bed822b11f345a28884c6ba0d413bdb9983b30a650453448851ffd1fce27fbc51fe77e8233b3692c181386a345726cc8d9895a4d208174d5edb87c6225330f10383e54d8225174260d3088e0c01608347c812b81a3b483fab99ba411056ae1d5e99a08411599828d51b1d9b62f3a54c2918ba55c560a227cd626d4da086617ab8ac01f22f979faaad364c964ffd2821594c36d78643a5733efa4142ad040be69179610103f2710e2672b18c1fd575ba0ca60a2086cf11d964fe27f92807532b988f7a40c749051c62189aca2067496e56253a4a633158863c143123c520a8a0c4833e271e81499031b089e947a08c45f5c8acd60b7a1a249fc56b72c4427f1358c63b74106a428ed148fab2143617faac033ffcca08f7a5744cdf8ec0c889aca612014cc2b1d1444428a4adc263b079f00e159984d2433b71d9a83195d6e130fb88ed362b816d4a415f287e709addc4440c07e51f65900a0d21a499808991b10ae836050bff7f4c8ed04ef315b8ba03ad612df7)
(k 9 17 0x8462bbe9013ef34812d770caf4db8210acc20d84886dc023845f6af432d3304711908347611c765f2144b0812295903d0a079a836dc010ae0386ffd3ee1887297c1c5f2384c46ae2141018361e03c6127e49c1a366215c82ab089086c6208c76ba3133ca859c57186e208dc460f5d03c1a37623199b739426cd6e8ec2b8788c0a3b211889c7af38c58a36174626ad52ca153205052015d00732471a87e469dd18f98ba291d8158d841182fab81c5282ba1193b48c55fe13bffbf4bc8084520f3bf7588c4cc4e07fc865903d4c56310dce61b0e63d836520c1433de8446a0d0d8f4212f46a87068442417ebbac91fa17444ee261e03fd07471886c353389d1a1088d3f20a1a95c4e090f2bb7011da5844a860f2c879597881c0484350181d0381584060f12a18d82318b884605b700c0add0a4024d1fcafc6ab2125d114ba3113f7e96d)))))

private theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000408004000000010000000000000000001, 0x100000000011d5048000000000000000000000000000) :=
(br 70
(br 148
closed1_0
closed1_1)
(br 72
(br 86
closed1_2
(br 142
closed1_3
(br 138
closed1_4
(br 104
(k 9 22 0x370991d2a3f0ae295ed6ba46f7b0139ed45235ade1449e357a36bb0ae510f8351a033721c14a14aa2ff40d6ba51cde2d9d0418985fe4ad6a3bd8b5d20e13aecac37ba674c51b0dc363f0bf5ee66dc01e7c076e0df4872bd14dd97e2b74a1c5b3bee1385207cac58a2b9d4a8590e39f081d3262af4df6e3dd1cee51459bc6e11d34a28b378dc0f57950f85a17ca542e74f6665694cca0457c65bd2f5c27e438573de183a5c7fee15544be8117fef70395144ac4a902a71e2884d2a7b40aad689a1f0e4eb3e474386e1a20d166f8a3867caccc4883b843a8fdc3061b62999a81b239d65466df6e0f834bd0be7dcf61b83c0b9ffdd68b4c8191c6a6fb72dc672a659d1b4521480e370d6b27c7c8e358bcd407238d89d0680d326e4ec484707bfba86fdfa4241b5d84c6e4725001ac4d68955835068e77f7458fcf6fe06b3cb09b42fde1dd20d63d44c7ba5168347b75b01f2706aec6c1ed4446bbf51d5caa0315477f85fe069bbd838bd37244a2373233b704a8b475b058dae30dcb60f9b02c8e031986f6ee9c59d69)
(br 82
(k 9 17 0x9907fcfe13bb0aea6de0796c09a3c3e544120d161b3785fbeac52dccf4db8ac990ae09536e9cf6a6e886a6c6950778a172d83c66904bf621e296c3b0f5383087760845d573196c0286095399e9f717647df4928079910a296bbcb75ee8615e154c565f87f287e91e570f1163b8362a3c9fa01fb7bc18990d7a03dd47c2447e9dc6cb62e91cb6563591cb66f21b7330044ee1e033737a67a4565bb705201012a6ae17e92dfb88a1acffeeb42ac46e1e2b02e8a6f9933106011b81fd6b117e64f666358ac1e2e2dcac1e6b1b80532068f3a08a6e0f910acd4535a542135827748ef72d9992e334ab79ec971288a1d1dca96c7b9bf2d7629da54434abdc94cf04098ecf5cd0fffcea6004958109a0157670eaf54dbc131ffc129d58998091ae7477af821e05e0414c0634f70711c811d9babec2f03b462d628a0dcb7ea8b16d1a7b0108a3704f49ec7a5e4714c5d5c5bf48019d81cd6250df491d0f141e9d95c360f330f48e0081e2c66820ce1907a9f4cecc85b1370a743b6f2bc9)
(br 78
(k 8 17 0x15d7a2b02c5b05bcce8ec373791cc3179cc7a0720c47229bc3fd41cc8ede46f1da1ae932bb1b2648617ca0c76e35b3d42fd1e9d68371adb1677a42ea155b829d1596d065694c7b325d8f48e5b6290c432d8bec76018ee0c17e91fac514c87769d15de47733d3ee08f456f96d06105168b8a5d69169be745b4efb976368dc765d3ab486e6d1d9a7dc2ba7da7be65ec530a4421f428bf4167b87c0e1237fd4456fbd4162b85104d6521f3dc3e5d0b81c2eb495c0e3b99793f84721b85328382b61be1f0b5715fee5326f758a5636b8d36cd11cde2d09114d26f6fcc19ec57169adbe629cc6b2080dbf6ba359742dc57b999d33)
(br 88
(k 9 18 0x3c5c26108f8af17196e640bf55a07158780f8a5b78985c211c1fde5b9907cf498a0ff90c6a3b2d80e571daedae5b9906b37c52ace9ae4a2b98436b34bf608ad9586e5b9901e5b0f8b67fb47b6a659b3ac50ee863d46e5d07a1a755cc51747e9690b637e43db5a2cd16d8416ec27f2b07c83cefd1b6751c159ea4a9947c531476850fba5c29d3a4c25b0bec1f274f783cb4370f825f168ad80d431b56dad9a42aea7475554d8857adda3caa42bd4c38a3b477bc93a4d2ef044125715cf9d29b3d96d3a02c911f66d62c285b69649a85b6977add921b8ecb6641a95edd9d0d495b532cd309ca21690df14b60f9f71ffe0e8ec5f61fe83d2dc09022387fc1f2c2cd02fd89478df94eb68bf61e1ba121d6d03e59a309d9589f9c50b2641bcca08451e709585ff7b816d7168bfef71b2648e6d35bd8b90f9d9b41639a15ad363487d1c84079b9ae220df750d0ef73141e8f05daae8ddc51ac8e4a0f3bec162b090b4c5024160feeebdd0cffc3920b4f77a08665c2ab5703bdcfe3dcd502996896ae185c95b0a57a5f0186c42088b472093b8b6691d9acee7a5f825cc1b1e8b644d42d9a437af0216c8edac58526cee1e07a1436cb6e07aba776d26c5fe208473bb6e485dac5a4c9acd20bc59d33)
(br 140
(k 9 23 0x2997e091d85f93fafe5fdc83e115863c33985f6539933434a65e5bdee0b007ebca182c3c92c394c871b82dacc221c1a993fb34c2f20b34b7887414c90f02690687d1c848705f66d974c9a5ec429bc84857290ae5210dcb8874ccdb082c565a3c81cfe9b238b42ffd5b364db7b15ec172a09921298ac16d2860dc3e867f2f4061f18c3f160187c94ea420bc508a1a1f07c8416da7635c0e369923c172a3b0f04d05eb9fc3d323c82d0dc20785f226b2c3b3432cdb9d9af66083cb4f117ecfe1593f38a433b03f60b1db1426d1023ae370587af6557425218b4261b3583d4a969ac7612b7c788e6b0f84c7b168ffe25369746d041f328b4ac163beca62d0be52a65158784e482b0589b0682d7a2d413dfb88e2ffc5699c92fcb84d2c20690b512b70a64177b8521f430972416da76b64f839092e8679b73a8c387a5121c72122644bac8e8b3dc368b17c8a2475f81b137385109bf17cc3959064160b9c1b1c824ad8a421b4ffe17e8351e174dc8e8f75848517597ecca6d1b3b8788e5d109a40f9175e43704f881f8b1b83ed38a0487812471b8841eda765e86e0d17a67329b8ecda0d83478762936c59223614a44360d2890ece82ba26c6c826480d0aed0d9b9ea348dc883484309d48e8b830a47a13413ac765ffa6c1e1a12de23d1c2fd0347a2ffc6f3d06a3b0504512d5bb708fd1dc3fd23f5b40f95888ec93780c82516be68b58a19c815f0b068be0d8b2a42d0780b27dd74eb458acde0f23f59a127b873dc1cc244d0e0261cacb40d47bacee1e1b83c060916b7db8ce8b2081e160939deda32a999d)
closed1_5))))))))
(br 142
(br 108
closed1_6
(br 96
closed1_7
closed1_8))
(br 138
(br 78
(k 9 18 0x15a8a052a8b46aa0fc6ec750d832e28d31cc89bad1aa66545f1db48425b4e82d360f20261029bce23706c79432c8f4366447a6d147a370166675ec1b814d6291da55ec123791c00bc9ed16743685de5a60c6f0327a8514bd93f2957782c3d82ca6b2992dce96800c853a5b71cca982d2b6266058943e410291c42690ccd2c205d1e47178646637090e8737b029d46e6b048bca41e9a8261b05bd0a4290b8d4f2637b0486c43321a2657a0b674e82427564091445f23bc10b2d9681fb816c511665360025301ea85a64535b2d0de4224ad94c476d09c1810a9a1d3af20bb11288a6919866050d1ce6c5b830da4ff60928066fef4a4e90d0e2d02c4fb128744c80a4a66172a8b43407ee2c8843527ec1ab62dceb49e4053aa451e57c8bc0b3709c5f022d8941a6888c12255916bddae9d1ac166f1fba5df)
(br 98
(k 8 18 0x3516cc9c4b68d3191a91719ea496087f63bc9f63537f1ba8b41a03f56edc0d0041a7a291e446420354ce2b619f6f22d956f8f25b1e83cdf6e660e282c68d315761603c2dac10878f466990fec13fcd5ed7121bda4c370596a28df31a4d839ac513843d6491e40267228773accc179ae33d0f4024e937b751edb44a6b8340d1088c7f66a87896245b96b7cda0083ed622dc5a9305f5e08829149875be3305fa930d0cdd68b324c89fa436f92ade48dfe506954aff4a80bcd36add3e6f8356ccd266f12b48122110612672504e0489c0c6a165a0c627510d7b0a65a7b36af4ee035b0166a878510b19e0a28910f1189dd413cbaeda2992d1284a035bc9f7)
closed1_9))
(br 106
closed1_10
(br 80
closed1_11
(br 74
closed1_12
(br 78
(br 148
closed1_13
closed1_14)
(br 86
closed1_15
(br 148
(br 88
(k 9 18 0x471e2b2171e2ad423ac9335e0049411acb097e590fb10acc30f30eebdfa40848e250ff45ff7be2985aab25a17fc5a5d1857e9277ecd858ad42fde916927c4374480e0115acbc423f46cc42cdf8dcb5840f2e8c4252047fd3c4b20925488c45d377ff85ab70d9e4343f60c4d6b2f101d765bb55337e5acdb5c507c80a348082b29f21a439a4051fe2fdc48011905f60fc948053b83f25fd2b491645fb348a4931a20a250aba2083f6e3065dc0ac8564f10beedc17faac2524910346302058f1750243a6d6e3312c2b603c2fd428143fe09f62318f88230290bdc6244884824ff592510a188340a5fd17e95fa00c23de910acba9106db8966c0d488c203b7428d801cd8c41a7fd1284a5f414d13621b747a444a12b62c8341e0c4476e7948ad8b673250b6625d07a6c4a2fd08c210d83fa4ba5b48c78595b80446615b23a0f5912096281e890d827a4baea749328517f56c0a1283c8f8db4ab3c8642b6d18858135741a090f188b81e31290da5d13878c405560b8d40a9916e89eb3b834c4bd018151207e406354698aae6d6c68a243e9bc51338a44b56fc6662b54243cb42ba0481295d048570f174a44219008af325a6f3a0c20f496296b75d21c4941ff78a64c212984ba0f971bc81e5d0d8b1750df4932074381edd389121b1ba380f67f8d4253f24ada003ba594cf4a6c5b3a0b014c3029859fe35136936e0100a772b00895cc3535c881a3b86c46e2612c8ee07b7995b0b456911ac949108d3f2da0b2dc1612b98056c1b11975369d06dd62bf62c46b62d9941c9)
(br 102
closed1_16
closed1_17))
(br 100
closed1_18
(br 82
closed1_19
(br 92
closed1_20
(br 88
closed1_21
(br 112
closed1_22
closed1_23)))))))))))))))

private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000010400000408005000000000000000000000000001, 0x100000000011d5048000000010000000000000000000) :=
(br 102
(k 8 17 0x7ecfafdf43d5d00e319f3381824b087e46c83ed5bca67004ba079f019185e330dc6f917ae984ee094367601df4dc9f21b88c40c2b80974060080c1c33ad237905d334301ac8f21fc80fb7108d7a2901d6ce81fd3886e0630ab48edc9f3fe46e792e9c468894fdbe460941c0c3e99cee481b8fdf492310bc8ea701cf84219e5571e9cc03066ae010183ec33ad9d0cd64472c8494e411f91dca213388c1c7dc9530066e27cf20918aa4ffe29825926e0200ce86e454eb38ce1f318a6b2c91914c61574ea393a012905)
(k 9 21 0x8a3d14f46bd0fec7e6e5391c3f0f9f11c6a5f53df8411bb2d2a1e1bb34ca29bc43e7c0cbd0685fe17aca8c8e4187f6ab0ec35054e07ff4e031fafcddd441329180215178f41fa09180c0888c034142bc8fcdc1ece2d1d4235d5481405175d45a47015a2b23f90ea2d4323b25f4018fcea1e2303a570a9a45fb433b2980d492d0cc5a010ebedf8064707e225f00ba87e0a1f918392bb1c027eb3c9790b4b93cae972e6631df6d926d8080a2d298eb39082907cba7f5677108210f03147567723918a91d32844ba5a24b35665a98d9a29009f82ce8ae75066692095c1cdc3fb1e49b92471698e1c80875923bab8ae1996b24468e42069f552292e8ba0d64b889fb3bbe1bb7d3e24819d4463b168ce113f07f279388677d3ca7e47e5921044ca3917cedb831a1835d402079ac0c3f050fc06df2325cc55996a0d3f3e8dd0c3359c9250041fb069f4c47d6484deb4fc8033723b7c7e059d07edf9d27e43f598ba3fb0629f97567d8be42b97a7431538893a4619f6462536a648bd8e1100abea6b22ca75be07cf993a7d10b1c5e7205ebea629649d80e1971d3a9227e9761cce8fdc420979f45a1f9f45a0ea7463e81c1ffdb9657ead27cb2a72a12038d4bf1901804225e8043a57186877e30bc87e661688a7e4411f97a6e079633b7a87f6108bc793bc93f6fba86e3b031567edf2316ae85a17865742494ee57a15004323b9208c7406193bed82f01bcb24c90ef88647729a1b182277b7670cc4ff248943441f2f21ff8feb4df0941a08f45e484df0a8fd9c1ca67da312f8e2dd5c224fc8ffc3fa305f92a6bf091b))

private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000010000000408005004000000000000000000000001, 0x100044000011d5048000000010000000000000000000) :=
(br 91
(k 9 24 0x1e47f0e8dc1e9e38b385fb1242a8307272ac02448241a0ee754485c3415abf30be4bb370108572bb732ec74bb0f070b1562a1d018363c1b96ce61a5d81816491fa0c068c5910c150755b9835075e90c74671385b831f83c920e0dd780a093e4f00eab4fe90c041b518eab8b93b9e4349e209849e1dfcd121a058fcae6eab658080d03e68c8609c4202030693ddc37b97309e017716c1a0353fa3f65809b80229279c8ef084f03ad80ff14b142e0127004c24f674504e212d8ee1dbd2ba186afe02ff0b10a2406224244e1a3f833cc3c1dcb0100c1a66aacfcb604a8cb61d406165bcd27faca989e4528cd55187fe4f0a602e7e60e278024f06b7ec74b406c3d1f9a07c8c11146e162a5310c0122d58b6013b8ee288955e6885b4210242a4eb217d9f836890a93c1501868ae0327d596d245a2784557b1c545a025bb3c9)
(br 163
(k 8 20 0x2e8845fb061cdb52f8341c540203af5ce7301cce4f456b2d5dc7f530e80d60fb13f454e76a0d433f8772419bf8cfb5f9a4bf54834bf61d430254c675bde8fe870543a87923941642671accf3e0e1e05731a1e685f6ea0eb3edb2b83844ef1e269dc0cc0e3ff218a915d72466ba9dc9e4611c348a4f08c74b50433ecfc161cc048a2fc1866092fd8754c21025ac5e770cc42090b0ee48b564009186c1a415b0ae4f771f03f6232d85b795d84a5b43e708cea17c909e0b1784504b4e40f83ceebb5719812695e90c4155ed8e40443648b5640cc6d1e822f8243c33674d0820e097303)
(br 94
(k 7 11 0x3a0d0186714c1f9852156300f2c4198d9786256907efe20f042e804fd069261b4a1f38021387402ae55c78aebd05c5fb7d008b207063faec1386a62c85402e72ac0fde68662a558024e66a0ba9fe481a5d23e7c892e8848392751b59a17399d6d4175f63c021701c193e730082c2a0adae185d20c785cea0d6307)
(k 9 21 0x613ec78b41093cdc4b060127d5aa3cdc1c5e45319dc342ec78ff623036fa0d1f44fb60837243f62e8bb1e232780e190d86e218f119ac741d0778564191ba3cd62319cb9233363ca63a2985e112305ac8ae5303bee485e292ea681a2e47b9da8427727975120d8b8ba1fd8da8a251b874cd1bb44b217d897263c228b8dc1bc18963c9f6228024feafad43a4f095821fd94f248c5f2114ba43fc345d27279562543fc2f92d7342fbc915114be1fd82a256496546da11454fb569a0175022ae89734fa7300836f4231d06733008bef49a109dcb63a4fc90fe58a3151083345771dc6406b9d0dc21527b24e45d0689546ea3243a4e21590a49e2f8bc543a9a73633f0abc33703f8480a7d6e5937559ac4a1a0605417e8dcff249e33556021b89f60b16f06e6eb39c6f0c0c669f8065d04c7fc2287f615c30e8d80e1f86c745ece1f85de11fd86e03b50fe8c0e4193d24a483eb2305fa1b1979a5b054ff7e7901036d112a24927e5bc937e8e7688df0c151be489aba1d06c784a1fd84f493087f62a00801e12782c97f217c99807342fb138bf240e2a7eea0342d6a21017f8593c7d1e0fb09e038322aff0cb5044f5587f6738a8b44f175d68f2308c3b7a228755e0c572f93c4f1501b1ee63048c2e5f01002468f1d3f08306a08b4040c18b82490fef35a20b32df4fcb603c9b3))))

private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000010000400408005000000000000000000000000001, 0x100044000011d5048004000010000000000000000000) :=
(br 96
(k 7 12 0x14a380492fa248cc6e3619c481b434e84c8e330b0921e616f882df07882208bfc1a2706350c202df0503d7f4b8685fe0425d44c183c0a1a63adc7a2ff13d50702dea01cdc1f03fac1acc01038a47d5a80783f5371192e16dfb1d)
(br 170
(k 9 19 0x1ead41a34ba86f9d57c3c5c03af918670b88d7c3e0b914c6cb11d5807b531b69f8ce970080fd84c1c2e0df287be8e06c522503a1829434eadcee07224526b830f0307a864e0d8020f50c1d1c7f0c238062239431ca5f0ff9833ed0c2c93063f0115ef2bb35afda4338188cbb07149e83ec398183eae6b0045c57618dfa1535e830f128b89c280382c4cf21c8542e0b03f9872cfb19a2796022bc0ff2f81c04630b81ea5145799f62e6305c5207228ee630388a77175fed3fdcc143a888eeb70709f62150d52076c8e77e1e2e0383b95d0ce601178515d14141f82b7cd2460a97c8aa5109cc723d63350da1fc30027edf570040657051cc7ac6059f4558f7cecc27e97fe176d2d97ec570b91cab335b414112ffcf2b6263c87fe5b0757f81323182253f34a28015703858250303ec07dbcad86b0cfb6ff85894b6020033e770b3cb2d72e600236bc96f748fb3f3882c4a8a0bc20044ecb57319cc69791cc7300898a6ec02eeceee663049e457219e41f20a5b0269429024f23d0f70c2931898783d39899f4b7973a1eb2d4a5bb7ad)
(br 168
(k 6 10 0x1199ceec9038ce0f5da9d5c5283a740f16d4b060a1f96ddc4182ef85dcc148195c2e9a15d52e2ad0484dc2dd15)
(br 102
(k 7 11 0x47d13f41c098580fbe060e9243f63891c9247061b892be5709ae22233cb00ebe211195f202e0c6607c9b9c40588ce2498329050460d3ed480c3302a0c166e0195c44372948cb32392446a5052925052d9428180e1664b5e0707f8cc8c075704a8285ad69)
(br 88
(k 8 19 0x10b844dd05838543f0eaac15613e805118453fa636da932c5737c9c30a155d0f466e207ed4e0cc3f62e93ec0f7507e40e86e1106da0a3ff7883aab3e82d764d63d716e8cd0db43d0881d7724fe00e897589466e1430ffd4e063f00c1aa77516a85419050c8c010cf844a1283854147ff10fc0a07314fa4a05c2e49b81133045537608aa784f20fc8861e150467a2b824222ae2cb9d10c023432fd999c4166f934c181d233f0db06250529)
(br 84
(k 8 16 0x230281d2411bb02e8a4d019981f90b08e1e031f9ac46051a4074a06be8980ff39aab10d5e6a2a26848b803fc550dc211c3e41be50eac43271122576133690c1dc41a8fd4e171189a1410c9fa7e1f17c82e391e854a52356b1b2c03cf99c66cb318e42e0b52118af1a88406a9150d5562754a6952e62e2e5e41627e8573d71070fc4b84915c4e60701ea44724112f8f40efe52bd49a0feaa4230194e2bb872ead526d82c4185f0828088e115820b1d2f9f9566d11d380c27e9e4e2470507294ad0b0a9c59c20c07bb0aa09574e26d20f80cc31f88d048ea7113700c1701b580e6e01f6060734ba81d3f019186b1bed8e14539048031b9ad0cf2b5730529)
(br 72
(k 7 13 0x851120fda14061a1bf32758d0600ce60743098589f07027e83f99b60d9285069078342906da038e858fc42a0c16695aa9c0c7e75ab370da66a0a253fa63108f4771fa9c5d975235805a0e19ac1a1b738187e2e7529)
(k 9 19 0x19aea36a3fe208dc1c4eab130dc6d1b6d5d46d3cd6a6d070b8bfc32ebc4c8713060bfc7599c36a96dcd2259aab3a9b60cb5290505c2acd0cdffe83334157e6900e17135d01ea4d43317ec570b87fa36977344c2ee09b42b85ebc4e0c43e5535ed30a055b57e850bfda208436756d2ec2ff231ba1429c4cdc852b85c222a2f94feaac0a4ae6e1b8a42a0a0f902776151fe81702b68783a3d02a8a13f4521e1b6d08c3633f5cdb502345f50a86d5f758786c29056314e17d8548cae6082e58ab02414ea57119b847ea02ec5008a4660a0f436d8329c0b8077592573a8781404c1fbd10f1ba0db4133a8dc4605ab0dc0a1b127e1a49f66d0414485f244dae683d5d8385eac6b6d133f0ba570b82e33cd1302e89199a44c3fd27dc2821735742af501ce269648550512266a068b923a7c1c2e260185c9f66cab80aa0a144c2e3f03fa4d08aa4d21727eb88072e0744c09c281815068189f23f2ba0f0c182e87f85f20483b845d1b83c1a293f15c023d3af2466da1c4ba8e27fb3435e6f589ba82a0550e7c1fd1e636f0a5c04eb338341cdc434e815434e8869d67d8be6a40060d3fa0f293885f37148297f4e8e854e36a0a0820e1715e244c20d586d12062fbad922f9ea25d4471482b18581b0f04fb0f4185805230d8349a0b7106f91741b9c00cf85c14070bb1b2c1b23a91d402c33980c0337cae80b33448b96db84463f2b808cd0b068fc5c4dcf0a03b9c3cd5a2a1e1feb9c4c3ff690061737c9a446078294a499aab2ac1a1ffcda020e9b492520a0a8d98249017f91fa86922e6692444115a924a40a89b487827d818ab830e8983fdc91c21383050bb3))))))))

private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000010000000408005040000000000000000000000001, 0x100044004011d5048004000010000000000000000000) :=
(br 168
(k 6 13 0xae52d6b847d070c4e1114e9dc0914af50a47e4442919ce9dcdc8e41a09e8520fa5d371e998a406ae9a0181d06310fa0e3364a147ebd372380e0320a7403290573)
(br 156
(k 7 12 0x57388cc71df17d861df248fc230820a022f0c8e80d64df0140f908c0a6159efea866091180d665c0eab80d66fa23c8fb03e4920b7d0088c7383b2cb24d42818920b0680cd40491f6a573904046db30525)
(br 162
(k 7 13 0x4cb25703f7d209755cbc18ab8887e5233174061d00cbbbe472f4ba2f819b918e13c888746f92426be0200c042272a5cb0b2310dbe6130680cdd5218e38099c370c41a398dce3aa064129374a657cb05)
(br 198
(k 7 13 0x188450618ab8629741ed8a6110c506ae29a1c3133db4fe83fdb66ac473101fe1241b640fb9f0c4298312ed9e862ad27c5e2347dc9dc011a8be4049ada8e83a0df2ae72874626619b84a6031b010429f17afd5c442b88ec97f4b960745eae9a01f75ee1134dba519d680107da9ac83a034a60e119f2e86642a50754a4e14a9462b24d63)
(br 148
(k 6 9 0x15a5d2995a53233195ead29af8666900c4ca457899520193fcba0959cc65daf070a43312abd5caf5691df84aa98779)
(br 174
(k 6 12 0x174cc3300894b9df06a3f41b09745e82298491867d94c4e02061043a460dc124d1060f0c0ca4351c8a6b901b6c3a07d8247fb1c80809b92905)
(k 9 21 0x2f58623f3011f8d4ba3fe46617d9e617c9a60c03088fc026208da97e332cc668312808749a1f98beb38dd56a5c6617db09f41d1083977944e00da43a0cc5203eeffcc044e348fc4e00a2874623507db06a1943ec6622bd0d2c27d178ae055ca1cbfe6025e8047453064661d1f80462ae03079f0cc15f6538635030a42998b082877330cc4cad031ab641dcc1919834331180c036cab8e169388890a4fea6df80a4e1a5e61118ab8ae0a035e8ae7103ecd20c9199cf9c80fd0a40c07351a432051183406bd13844691894c1e7d8cbf0411f838a60d741d1355c2534a0c1cf30d30d767c020097fa1746e1ba70163703b4a0d070c62060ae0703fda57fa6c8657e0153351140613f404521295ccc072b8cd4c149fe2eafc67d80811238d6fc32d20099f6d956f2934031faa4d2c65e934050719f6033e19f2b937e806523519f6bee61a8fc625f2f4be290b2f45e4e631a202695ecf9ce38559f8d4840a23f235190288c1a030320a5c95c8c057a17cff90119a98467c1d0144619ae9f4065f01186ae9f1139b3e5833348367d06c71a974691893e34dced8988541b1cbf356909cbf8f970fdbe3d79989065a82d071e4a2cd04623f4180ab8be3d01c520e4a47303889289a7a310ae39f301c315e141b2e87b6a3135031b28300c02621f50c26311f4e40266af961998e5d1e888a4133ba3c6a0e14818064ec62eb7c7e1776c7a9f2f80c0401179382961019c84e17d5c0e6a0081889188a61019721bab8178e020dcc77257290579)))))))

private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000011000000408005000000000000000000000000001, 0x100044004011d5048044000010000000000000000000) :=
(br 84
(k 9 19 0x2f1300e0302abaf40281cdf2021143074ff600814428150d5d4a1d038c8571e81f60104c0d0ccc03808bd7a330893407d8ebf8ea2b9ac4d7502da80f644d2b8bd520c9dc545c1701b18028f068e43a088e66e2683fad64707406466605935527311c454a1dd901d8e63ad01d5277618d40d39ea8021dbde50143ebd0b89a4101ab9ba3a6a838856fb840e05f3319a24ff9f55396660f80c0e57196cb38cb33528758eb24211a2482030bc6a1a1f82c1a0a015be7e033e8be4391185c059fec72173fc8160a07f315c410b15c42410f0758663839b8ae0b6a124286611d9076b401a687405013ef2833249c55c22a500cfa02a914efa3a118ab383a26bf854246c124fcca0d2f0555cc72b8485e5970814742f6f91c470ab7c1b41c305c2a0685b7cc50985d1415233f036730bda98c141c070b86c4713f45f24f8243ff85c645ee1f30127)
(br 88
(k 8 18 0x335a859b566028b475963644e47f8411ad5bd48f2be46e1f907d85867430ffcf2479d40a1679b14166617cb68613338834baa50ce86970dc2ce236b44354acff03ff0b024ccd40165d433338b3827d4fc0285d98a9666d6e8bec7137574661acfc24573b91c5a4e3fb18e077d01de40b844fa014ba1a1cd90aa1d2eea5989aaf8e3683858cc3cb30d40a210d5843fb07f67e66a509c122f0c93475647107a0288db7acca09a0b6d0dab1c5b38e2d152c87e54ac85474333759586199a87b2c0a87f6660906a65168ab89e4b2cb119d)
(br 74
(k 6 10 0x8a2f4473a368bc46126e19846fe1ff8d801a7228b9b24d00854660a92466362b8e8066b09ed4243c0f2d)
(br 174
(k 7 14 0x415782808d67444de8d5742219014ca5d134015d299f8d4009fcf83c3f9b42c7e367b40fd0780774a6ad9d16998350b1680b3f16998350b368fc0a1a01814028b898b56a1e1faa40a333709082068145a3f010bddcd5598fc5b2e2a4e01666239d138bc324fa7402193f1a819330e4862701051d)
(br 194
(k 8 14 0x2cc6083e59a7d3f0dc6a36ea8b32fe83ee08569c3d3500504fc5abbca0042c5a3702a7e2dad05c862d354e6171a83875ac011e8740618c2c46053f3e8da017043a3b859f8b4dc643db76702232790287e2d4221b22b38850c1c211d0fcda661e0186e0a0171dc2a50e41a17c13f00a925a0bcfdf47f09f9cd16da878483fd06b540302a063641b32cd240d11ecff0b1150435b383fa63153f3048a5a058fdf4570288657c311f6a633f0f27)
(k 9 19 0x1046e0519924ba0c8429d2ec28060e4cd04d4228ded414cd09ffaaea79ad41a6e82710f98bd0d85240287c05756138b68581795c676a16011ac16420681621119566537b55d1381605047562702da80144c46666bc117cce81700a7f56a0fe802dd54886336d4bf35a67c20676a410b0080a6b27108822709ed57419109a83865230282c5eab3d42e1560a6bc10bc1f2167aa4dabf9f827f8580505e09f85e493cd6a163f0db30617ac2acc2c6b012ed598585c376a17c88cfc2cc2c5ace33fe74a50905c70cc2e8fccc0b3a070fd8605c76302f6c8467484ba22a74fa17dadc1e55f8217d94d0c29eaca686ba9d370a6379d0c8283fd0e89a2ffc45118dcdf2390ffccce22a367f962a53f5e1ddb2050715d726ea68c832228627c9b5e2e59d5e110d411192b4920a0e4fab9ba9a87e609a6757808450d4a33cb124ba077c9e8383222869d02a862f9a398249d1d7d01d965b6a5781f6cb0cff1933b655e11437f01d96c60f41edc0889afa32050e8b4d9358759a2d1fc26743f17fe4fd6e83a981ad13e83d0e83ec8ff0b04cea1b03afe5ffbe99885074da161b017339d10825f49fb5e1524fb2e8590a9d6d0256a1d17fe1b0b99bea987d332d59c382e570a834573580d950a15c2a0d4289a9f9191cedfcc6d13815cd055b4fc15851680eca0b85442e76a048dfa27457cc7eb50548a7773026a4143d174544e2163c70f))))))

private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000050000000408005000000000000000000000000001, 0x100054004011d5048045000010000000000000000000) :=
(br 168
(k 6 12 0x17a6e198285cae7e5aae47a33df0cc4ef2cb01157018a4f4f21e15c665d3f01862049769c3729df1c4663681918cb3f0480c17842b8543c2b88c0a7e52268b8ae1fdad)
(br 148
(k 7 15 0x2933208dc41829046f466c8587907e80c02dd05c2603db5ce133306e233f0594df85dbf0bb659cdd189b2278f5a0195c8e418c45f2b50ee3b8687802030500c7e16df1737f6bc06e02770bb76b401afc14182bfd5b8e676ee0d182e0b80854015b7042addaf0f03ccc1701f263abfc2e02350b07d8573f0dc6216cb15c06010be5e6e7af39)
(br 88
(k 8 13 0x1b8844e77086be1507d8e4091744e0fe89fabe4fb17431cb2310cdaad13f55279d78151895d0f1c14028c4042a3eab88cc63f055b2a9048cff051f402f33197ef84cc048697418e3974e16da7f4042e8a8240263a915c123129c0534830f02abee101824ee6b0162a0d048cc15cc5c078d6ca06418fd5c6b238b87e5d2300601004fd0dc20a526c83c628301acd1ed59e62ff3eb2cbf62b8e631067074e06173ac5fb23e111)
(br 170
(k 8 17 0x2c4647028162323815c4792f4027e2917a7abfd0f0fd46370188c0a17c82d67762487e896d310042fafc55c54772418cb010b828b31f8da0a2a01815c414854c582cd0fe0eec2c570bbe97ec1f004520d01af43c8e00fb0114818fcdc3f23196be5a88cc6525a8b8281500d589c5f051748e11c445201ab139eab89829372291c2e18607d8188c2e0356068040617770c6bd1f9495c14590fc3c8ec315c149eb41f9386e0a01974d6270baa446471a8b50b98b340b00eb7557a0a26121cd6596b90055c270baa446471ac02cd050953)
(br 176
(k 6 13 0x4657ac886231fb84c306e06170b1fafb2c04019740400a9d1e310b6c9dcf55c012b908cb0c4160a57011d02e1d028095c411f889380f618fc9c17a91a86a0d0026faabd0509)
(br 196
(k 7 13 0x6570085cbf595d80114818fc6c99866156714ab9b91c650a54ecb013e8020b148b83107bb4cecb01148187e475615ef402210598606ee0b88caec317c5f0a4e2c8b20feb7fcf11fec3f3718d786e0f058dff4304999c44fe98c1a3ffd960d319f8876a520a4e7da0fe99f64292ca7c058bfd46063cebc521a711705)
(k 9 18 0x480bda5d1788623a900cc67715c13daa9003da31d482948210e97fbc2630fe9b21747e31015ea183d01a18860fb67db38ffb04aa4b2063e27d1307e59f61481b520a14804c68e2e558e442772383f518582907ca0ab8dd33d58d4ee065391ea4850030ada10686e147858c6acee428fc15089341fd6cd59dd5cdc3f2091883431f8e446a323c15371068c0ce118c52010b9fa8c346a0a6600a9f150d6a45ccb549c8222680c3f61a1d5222db188e4cc1501b382f4d5498ca50c333588c053132d7a574505812334de1710546e170280a1d5589a068050c11710b8a87f667ce00fb5a8a9659677233e90a2ac7b9a07eaf5c20b80834fd662b8d4063315dc4c433590b03132858187e313bab8ba461fd9b81a572c9f43fb6588d1efc07e977525e8559c290095cbb7f0fc8521705c040d01805863530c0ff0e8041f6cfbbf0f0fc3e2c8fcdc2e4715c06ee0e4d6770f00d48170d0c4045203c841629030500c8a47052330b8786a030d4570a81888582a0107822015921ab066062173bb9b610484170be17382f98ba7d06882ee174fc1a412b87cee1647a28d6599aeac3e7703118ba0d007d89858188cdc0a5aa26b3518182da87e1f00657e1739b91e0c40c2ddc462185c3f5200eacb3ecfc041603fa670b0081828be403ec2e2a3d6d96403ede4b21e0575d11ab5488d7d7a1488c22bd07f82abd0563af)))))))

private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000012000000408005000000000000000000000000001, 0x100454004011d5048045000010000000000000000000) :=
(br 171
(k 6 14 0xe2575997cf552a52c88215c0e62038750c2a8adf118ee75044ee2a1601c958e0d1b9f10abd2b994854111b7d7d74118885c0c071cc338e0305)
(k 9 19 0x1cbe17064ae65088e57a7986404e33e1355c8a059e822b49955df40214ed40567c8bfd292fb9e382e0383d348397aa4a90138cf81fd9fa14ca598a4d605610087702bbe49ae78ef2082ea161fdb7c751180e21474fe8421311f9846363ba94e114f9828a803a39dc2e16213591404894d7be6fd08f3a83cf803a286cd6179f0fda804fc4faf5d42f0a6d832c7770d9ac143423052d60d00432290532858224d0900477008350a2a65054ca00f987956464d1b030191ffa8e5cd606f917fcf80c5f339afcc07e42dbe0fb5430be920125e16b40f03afc46471149a1fcafd7c4c5c8fc2c8bc206779238541c03296b0bb98020441cea2a733d03c2a348653eb90aa688a473d5701c521ac1c536a0f48abeb314bced95a26b65c40be1095d062f2870fc923f917877089ea1825bf03abfc1fc8fc24076eb7cfbc21f80f7dbf5314c0f4a1e47e5d150489b8e2b8543d4fe89a5763c2863877e2b87a4dc72e862072f9f0011ec3f67c1907fa9d690fb0bb6a57d93383fa0559d3ebd6c9e806537095c2e9ae22b9343bb6fe2d4fc120bee82ed20501a2a1bfd2ef3050e85c1702864847502d9f67e02148454a03c9b5a0b0884e386b478350a650b1088c6384e94ee0a0602c5452218a4be0f2388801bd2385d141701a6812472fd2ae81e4707e413a80c021e2323af87400824162e1d0c82a9ac8ae156faac152cba9345e3137c465de10fc063163b85c54a07f23100ceeb24d399484d3b86cc4ae2e2fadb7))

private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000010008000408005000000000000000000000000001, 0x100474004011d5048045008010000000000000000000) :=
(br 168
(k 6 10 0x78ab65521883c5d2323b7c442e9b905be9f5712e0c85d6457c73f0520a3f9ad08c112b826da6e41029df7c2bf)
(br 153
(k 7 13 0xd4162bec0c190b8a4020ab227e40fb6e87f2058455201bb87269c43fcaa40a0b8ff2a94fee38060b00c17a5268174feaa41a8dfb7607d8285ac83f37238171ce2aff13013611f8b2ca165e9b88c1705e1)
(k 9 19 0x2fc051f80a264fc80b0f760ba7e8307838820f39cdc0ca70fd8060341cdc520a20d4e37bb6f8540b57daa40329dd657d808a4145f29fd08d7a07c070c1fb15f6bd033598607f9e83ebfdb29ca729cca750d0b02cfa82519ff7c2bec04384568db417cc1f5381e83854fe7e0300ecc2c3d1bbc2354394cff2826eef8292e4a6afb010517c82a118823717ca7f474009fcbb57130a80c3d652fc8c3711816411bd380fbfe673837236f80e160a9f43fb67d9f8d45f21299a0d148deec20dca945414cfd3fa3a0a878283e41f60069cba7529c34e113fafe08a94165cf08a9cf7c0ad3a383c37e88e0b4493e7e026388fcb042c7f76e60d0514e1fd8c40b76004154e538ca7f6a42137c5f2059fc62c21bf41aa7a94d171ad4e5487cba3d89295be0b0d15c065d94eae7a29370dc2ff231c27fdb4f95c144f95c9b8e1b88c2e0635134227a0eaee1c0353a98ba52398bc137094d527a3e8e8c41fca5d7ead08a946a2a0767d8be764c332b84a7209942cbf2091815054077fde19fecdc370c97a07ccf80f901b7d9403ecc185c34311e894ca0d0788c3e01c7fb75478f1750bfc26c21b42c0cdf1c2f8a8055ac62e62e37030e8287a8386207370948216260fcd612859b817be0f538ae8f1d2685dfdf43fd99c5e03c782a466b6a05c2c19858296b71cfc061fd9b817be17b502e32296381713a53d407ef088ae40b6f86edf7991af40b5a9ff6d97502c622317614fe80d5c8bd48b9010ff90b528194a01c72e4523f1985c335e85c1d36b3ec5f207f207d818d6d44c19852060d5c85f08287e1982e7e4702d9a1d18a7f5840b11d483c1d4460d31668b8740f33055359)))

private theorem closed2_8 : ClosedState 0 238 (0x200000000000000000010000000408005000000000000000000000000001, 0x100474084011d5048045008010000000000000000000) :=
(br 167
(br 104
(k 6 11 0x1134e7f0e8f222bd054fe3750cfe2f90114d4a153885215b5c714d6a17c82b5e6a038a74fe9dc0aae008225f7952b98027f529e40edfdb0329d0a02818e38e1563)
(br 168
(k 5 7 0x5c9f8aeb92fdf85e113d01c2ee65c83ce6db21)
(br 117
(k 7 17 0xcb3c9a55242934045f0c8057a115d17c2e79b2c04bd5dc7004355d638c715348d4021b8d45f21d0060117c9a0113f3793fec03009343a15250d50e1046efa3f25cb433944d0891d0fb5f0cc4647ad196fc15190048e0305b9570064a5d5281c3ac601a2482088754a010a8780e6b372380e0117f1c15cc5e8041ea677004be4b8050f4a777910a1f372e8bdfc011ddb)
(k 9 21 0x1dc57398f70cca21b84fe69ad1fd4d7a61994440cc18fc83094324523c28fd5c577510c4a3c9ccbfe60a020441c26c7866d92f90ad24292934dc257702ab8be1dcdc076b539940af2e634abc651ede8579cc7b86650283bc866fe215566e03b60617cca7f075e90ca5148140d8cf37081c17a083c7eea33ede6a5051523c07d9e4bea517d4a07011539832bd2fb190a772397d5c5752aa4e65f19f6a529a1cae020a1acf4027303c71dd8e548088e17066bf690bc78ee5ed963ab8116c97d5cf4152e40ff0ca1c1cc308b64151bf402ae0acfa183ec29c7a4543110ab881fe49a010ca1aba99a83fb228aebd0bb7c540308b7c527a7306e0245148294343bced835a15be1632d387f62a0555c5211119e8ae8a1e55c7e5380c41a197edceda73374fe97a428ae6a0ba68a8f40f15dc22f0c8a8ea7b4e7306abd0c9355c02c8226ae0f423131e6b0d5b2462a056b4a74a1dfe2a2e7314da8059fb7efcad97638be4c67f901e1900c6a5f1143528330dfa35a720c6a8221afab8750b639145c462a730a76c1ea181fe29529c2cb1502d7d8eac17c1aa3b48550d5c0a97c32ae17d0db2033d9f03fc21b48349baf8d58e191503fcd772349df63f0a5af6900bced83581fa823dc353b987a1eaf9cc0ff17c658c730a87a0f57298c687364443f5367d81ffed9ce941e9cc2a456ca1d6cb8381901038ad3c8cd5c6ff03fd722b8bd7a222a3c8bc0108b645e7f90385e7c177095c2fab8f67d3415f2c0e03b603b1bf8195f008f4b9038be415cb02abe3d63a95d))))
(br 117
(br 170
(k 7 14 0x2c85fe59858da4a1bf586773287f984d570a8af6a17c87e476804dcbe173588c5f4713002af5a0582a7300a1f082e97e9bfe5fdc87e0507f8015ca1abadc017309a351359e5016be0165805151bafd5ad95701feb5659344d5f730d4456e01822bed95b9cbc80e5f729cd4a5963)
(k 9 18 0xb88c6d051f81ca3bc80cba3fe55f8b2cd00f94590d00c2bae80c032ef2c1f98d25917c858f2111f90a42ae8342c7215abf72a7f42d96d20c834069a6e0ba87fbcafc1a160282c0601ae9b8820d01dcb4637477301d7acb1a88c74070e8750d352e8f25915626175df31cc135f85489428bae892750db516e5f072bacc0a39874afcac6069772c075f95c5f4488864112bb957abf3701db40c3c068fc3c1f0346d0f03359b83f0b0343caeea231cdd61702fd60dbd05c334383fab9f31fb2de414165e4142f965afc132c8f9351c04db034e64d1c878790ccd6e60e391355cdc2b81e3313359b9d4042b98c721ea32bed1c8f358ebe87e0b368790b11f08460cf841f9028189a731cbe9d6731c80a75118a95c04dc57d816893f1c266155a98db45e1a118040a3a04606729a8a8d257d973e602a5ab02cbe1d2b83f21fbe02d0b1e02b99cb7a0283ce6045cd72b547bc8397a23816726623af8740291d8c2a0e0bda868e5072f472571dc44be16df01cdc1b97c26d28e1b8ebe8852bba80c461dd65c2872b8647e0a5f9e4463965d48061f6f9ac8e32de47e0a6e024a0b95d7a174021606829a48eaff054ba053e964531f808d6062c94da41f60591c2e6a85dbe410502cfc0fe83fd6e6fd05454ae54a020ff2badcd66a1c4d26d8ae9a0fd432c9fc349a8041373c28370105f301c66a56f816d59655adc37099b4e20a2c854d2d907d8ba71349a8180779859a6b4073980769a50e8158de4150e8cc6e0b80c3e021b9dd6eae3683f637eef97a170dd74fa013f074d48f7e3f9))
(k 9 19 0x351e060685dd43d1d454c647ab8c8331514ec82ad60382f06573a8ea112bb4802b217c1a7ea71d6145f429a8acf801006650d6943099fcb217ce2330268fb5431ac9fe7e0315bf15cc60b0682ff08c780c8f0194e1f207e325915398a45f32c543f1114dfd58d663a900c458902d5c3f034162601a4ff4347f8d22bae47367ca187f35b3e0e1e1ac5c1e86a9cea06f2838160f57470350607e46df9b9403561e4183c8b7a07f5645290661f1e00d39869f4757015068583c8e660980ca397da0c4529ee40b51a242fd47699f07410611fd9fa0c8c190697a73010047a044f7667c448a5e47fd398e786558547d0a85df97a07f586233e060d67e364fcf2036515750fc1fa7c8e0b41a183cd266191a57a155f5710af23a97c5f00b6aacfc8cdc368a9cc3a85febf155e8a46ec21867c570ba683cb229cfc1e7d17994f3967f9054522b865ed9f2388906021c416b3653082edd059fd687e4119987a1507ab8f23d5c8e22207a8e6ea1ee60ccad20f9f0705d720c85d340e57066171505c04572e4541e7c15309f6ff842f429ac02230380e2353be10c3c46470b80f91fec52821b8bd3e53bb45f4ba091c555c5fa7c5534078d50d3e236e056e4ae530dfa730095d342e40534a66a0021905c183ec5c88d7db26fd1eadcc65e80dcc0753268a601110648eaf3e0556f720a8a444174d0549a010fed96173482b56b757bfc702c41059f81adadf007df795b82c5b83b1c169f87e8ffc0705bf8173f6fac8410fe41f21feb7c876c864db7f228d33e0f4617b06170b518fcbe7f53a5)))

private theorem closed2_9 : ClosedState 0 238 (0x200000000000000001010000000408004000000000000000000000000001, 0x100000000011d5049000000010000000000000000000) :=
(br 148
(k 8 17 0xc70a9545513ceafc0f2b456cd0fcafc8fb20c670c83d246491f6dacd07e447dbccb89d569b50f62c9c719d081f7c248dc96035aa2424c75d03863a4979082b0a8b95c2965906130a555441e73072a4e407334f13cb233124c4312f03142a485f21fe8dad43551f762494f1326e1efc0f650bc2707c88a4660cc921e1985c4e62cbbf2ece9680ec93f015228f00d2236330f88c08959658e0adfdba2fbc90492b319343f9658928313439be491983f996803258ce9d01c7f25fea3ecb47e06985ba1593f2611f8985f6b34903e467df315b)
(br 196
(k 8 19 0x9ca4be9f17c1c13824bebd1903b3e4038a5f42ace019f5525928a7c7cb601c55be990fed420f144b5040a52c548e5e81e0a5a991fc2591df5ec7d671649ca70fb84be513f0a80cc41b5b02a6d07cd96cfa2ddf5718e621885542429440aa127cbd86203671093c7e5b770c4123f85aba7087e095d729ffb59607eab8f6313ba14272ea5c12bb510270c641fd0c47b169749e542d2d8185a1f85bba9527c8ba687d5596dbef66d178a2488296807f83f47ee1218f6131fb887a571785f1c174c87f4ce633a03a6dbe2d07e2d1cc0e269d315b1c24e9e564b8d67d135083fb3e83c099d1444e054f15968297d6f8fec76f84a24c40eaa2f4a20ad3cf691051ed94b4f20fc9)
(k 9 20 0x118210d17d9b411073d8c44b077e2121beb5110bf4aa57f37b04b2f7b5ab7e740a88934aa2b4e95d740a884ae4e89038c44d8146236210915c2aba3f974960a20527ff9a566d82f61da27108685fe892f2e8c6749f2bf2d16655224bb3a5a7b36d084f9cd0147e4b384aa4b3108eba2302a749e2aa1005288d4ae5ef61ecbc6267018d89d0547a517b2f1884974b4288b49e9b7b07130030c9495c57c8ac892b8af9cc41b429796804ef87ca22f3d968fc060eb10ac15988bcf65a2617d93c2b5d5b0da5fc93e4c25f82fb2133809034f8d4973b364197fe191b95c0613e50e2b27d7affd32f08ee3d2b83c060e0f574326b4d8ec86e1194dc1e2b751966a3f07a4be8da434ed099a4ff8ac0be58a0e5917ec562fb4ead857088adf43f07b7c05f73e6e4725c3c1fcb852df4240501b7c1fd8fc0adfe19d09613071f5623fe15b1f684c4111a8060fe9343f921a78c61908ad8b77e268dc3cae15d6c3e87e83e74420db9c8fb144df90ad0a048ac3d7f29d23edf4a137e43f2145f40a61c11baef7090df4721bce8160cc4572e8843d2b81a62217d0c426b64f07084569d022fa2b4e9886a0e5d872d3321c15bfa8409338be52e4f8853f23f012067507a7be80dc8f82fadf3f2a8630fbe9dbd84e092653edf075090edd01a123bc165039092e87f62b3f8989f22113a84bc073303fb716f82e4d07f6ea3708e2682a1c17b1aa3557067d9572a9444e0fe9780a721083fa664d2a467c21981caa869e5a0ae3cae06d367d6d0971e0fda48bec4611f6593912415a4b7ec8fb2f6a810564e7cc050f904bc4d0e5a7b5bc9)))

private theorem closed2_10 : ClosedState 0 238 (0x200000000000000000010000000408004040000000000000000000000001, 0x110004000011d5049000000010000000000000000000) :=
(br 156
(br 84
(k 7 15 0x2b33278fa1c4e15c0ea11599a1c4e0b07d0a0b0d8f166167b1448a2b0d01692df06808285102a17cd6a6315a840c1d0ad3c8c6f9fd34561584434110581c569e008240cb4c77384e235106c1459a3c6c47aa59b7c7e1180413d601b184693560cb546e0d0893ce487538d40a17f41a35df6da5)
(k 9 20 0x33885ca3fcb8f06a0755e59c47e4603a9e37339595d4e09053540bc2558fcdb3a23ec8f09beb7c0a3e8517d8f6a84c7e098fdc44784cbf97d5302e5bd86643a095cd153248661d6aa68927d44834e19109a3a6aa6d5f144f2ba98221d2bcfa87570714c3580a47755b3b9619ab4df0172cfa0e10a05208be5c4a61781d244880e4d8ed8b97e693be3b5240e17a9be84927e59dca3afe124a6917f03ed5a71198767425c28344dc2ef80c0b8e565a13f8ecb2b278a2056a83800828fc34274281f9059103f26e1b88c7fca9c129357bf4a09f261215560eb189115d9d86c44c1feb7df424908aecee2fe4287ca203037a25a12513b2473e8983e6333fc360b8e259f4c70d15fa228e57f6362f476057f412706fb15c6fb5cbfd887fa9e17fcda7d689248f198d77c4287f7c9213059d0b04411493681c0506c9c05449f42607d9c6771c9fa09e560a75b94020923284ae0723c0607af01f7c018d8ae03389c8edb4358dc1522333e923863e9d944df2b81cdae21c80aa235a45e71cac2c6595d248fb1982daa0f95d42110453c33a793824bc1d358cc1f7688c161215fcf944e7204fdf49cb6a94c2b0349dc41cb4039b45aef388fc5f20fcbd837c86439090b0e2165a9b3eb2e1e5c8f0692c0917f4ba9f2308d8c0d85005249fe6d2c1aad2ece90a37259ac4e2f2144e49438a31eae2b8240c2b0e8ccc653352744e199445ec62be47c0607404060d87050b18c22e5138240093b94c726ce922c20055226b32cc1633aa3a125be63890dca22b25a097968ab3695bbe3f1695846942d21427de537b59))
(br 148
(k 9 20 0x8e56063730a44028330fd489597c6e26a451c349e5a0a5b69f6595c025fd17ed660bf4913fe76cae2fd8820fd59ea90e2f9dc46c657df070ae090fe4fc1387e7c15a4a0d6663a1c1fa4d3900c5f2392c34364d630340eb3439876cb4c4633ccc6565714c06ad38866c657310640ff01ae28731390b15db756134ace759a6cc55a15d5b2c0fa14b4638ad965aad3155af4342d2f8cc041b3b8a41c290c8392b03004560393f61d97b6768dd560701d22512680c12ad07e472e29e4a639c43591c82872fee68c407f97ba6cb2787f26919d694c830b03e8583129681f2495cb44adf7fa114d060045206050058eae19a985b7c1180834634724a3c6e31e395c07fe13035e98c340ae1453066e638057e9108d983343c298c4712625a1a456050300c568ff58a1f312d2559036b9f595c77636583883f3046373ffa240a11e2a795c2b1195efc27fb680610ab98cbe111ddb6572709dcc272b948395ebf1198c2794835a6b49401138a4d28f2b83e0881b998c2c5ae89850a050524b668e40c0e0f90be962f88272062ad0414c3062580c0e0157137910e7100605ab419479ac759188985fd06831af566db290d2b8cc5765808b30d44a6d2c3315ca4466e625ae79d)
(br 164
(k 8 18 0x488d4a238b7dec662b334f6263ea0c6a3d8344d0c7d278f4763728a14e70f46e96319f44aa2858f12ce2261da8c1f96f894d46f8dca2411240e1fb7384df50c075f894cb6fa15ce132ea18ce9fa10099ab8430392a84289493c0e2b0b0301fe6306729038180494267d017cb7dcdb60f0e15c14a3c0c1fbc31bf41d039aefbc9bf42621bf4314295d879630e3c1a7b09e3974020315cd6f441278070327a84044d50d5a1f92154267be44807032510a83df790d497426246129450a350986a02622634b12c055dec23ca467be1343988ae630359)
(br 84
(k 9 18 0xac2b5ebf8511f98b4c8c57058b456d33f824141f208d50a510e4fc14ab8acfe0a429440ab548a6cb4cc1d18944631985291238e8c534f3038d46256072d300a8dfcb2331da88d44419a1462721d1093651148626b1083311510f4427783431a8381deda28449b73a0de8f645058c55a3310bcc788f85229ac52510d8286822573c8ac0b4ac7a4d3907a4dd3632903817e9493e57591dc5615822129f391bf3360a40fe6b54da49882d39558c415937ccbfa0a40e2bdf79d3ef0aceb07e45924cd988b6b40c5715f7c0fb1d8627b6faf40fb288ec72188bfe0b037f1a7be49059feb453b7c3ee7148f465a1ab9463ccdf431289b5061891414368842c5a0608a0ce74195a3105a0e3d5c06fa2b8345a332180cd68462bca84c50ac9a43af711340ab30b5686e1117815ec134e5fd362b8aeb5aa5a159150a0a272222b42f888a0b3c828765a7d334f)
(br 196
(k 7 14 0x269d7d9b1583f279168fc12df5be057b1684f144bcb4ad24074e6bf794ee98052f2d0b26c862b971be51028fc939a0cc56966102f54612e944bcb4169eaf4c6489440fc8685b3692f6795901593e55e0a02434fd241306a84570342ff61018fe9db349199680d0c64bdf28818cc45570385bc8a2431853a531fbf8920ba17d31)
(k 9 17 0x4294473cd997471e3e86c8e26478ed643b051f81ad386cf4cd3ec790a3f2328d36574e82ac4591f83f68f13e4af7c519f41c3a435083b3a0e8987287cbfb8651028346327e14a2351d592d15c4f9509426d6f9980c15d42a2379713e5e27cb8e7bd3a0c6db0702bc825422d27e989fb060ae63028384e5233a5cfa2127affbcb48f6f999e66710afe1c57ed98c260523813538155ccde413018067115cbc3a332d2c5a60099828136fd9c5a77b3a562b8764b2e9783b6fd8e90ac20e55d86bd0ecae1c792e9848506a9e8c76099e4c251868d415be66b21633565be5fe80d0bfe0c2f798a456bf592fcae3d488c6c74f8841c5d2f25c065d17a1b8856144340a4f03f999968cd1d5585acd0b5c66dec4d9e6ab05bf99be9be148cc7106874660eef959687af616e5ce99629bdb7c17429214d3e678306c52c20711fa27c99c0d2580e742b593086e1d42005290fcebaf84290a6bdfc02b0c39d6453383a85e4158265206a12152dc20141a0c619510da157e83904a897c3fd600c5f366135896b886107fa612d3dbf9b47edf330a406575092c27cafc26a1224291582b27ca3fc34758ac379c0d2ba2413660ac34cfd62a6c0d25d9ce8961f1b712d4901c42834520607034a23efea102c1a370341742663f7d31))))))

private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000010000000408004100000000000000000000000001, 0x110000000011d5049040000010000000000000000000) :=
(br 162
(k 9 21 0xd6d44b1506151e4aa009541ac29ade49f20fc855421ac1f90a93e4bba103f2044bda60fceca5c4896d5419c451a13715c9129ab4ae027e26037853281948741b80f6566ad07966caae25a0c1e2e5503c0fada17d0042a3f10e0f136f819a63f23035be3f1700d42236b2bc1a011fa283fb058b505d089f27b136fa58a113589ec03c9f206a1891b8fdf4439edf46e053887f63f6f85784cc44879c40f01e7b17f92c2c1d14805967e263d8d41a33816231205efd08ca3f034aa17c9942df5240141b0712a10ac5e0a8692da6af12d4249131667d38a84ca1a04d27ca889606390de50997f6672900abfb3034a43aa1026034149652548ed9dd9c401c4b141a670e09acdb64b00c661ac64190a2ff1f0b04b0b290f83c0b890660b890f8284803638a2490a5b61d850243a961a164e258cc62a887c8a16118162357dc4829094482da80095c97663350865010692c04816cc4b1303293cc2f9328f859b968063580c34358d4390b81969dd42214b2428e5b6d3af439683c342c0b068543969808592d0325c48520541e16ae23016892d0337055a1368482f7c229aed4aef1658c61a046bf9c10ff4924fb3fa5)
(br 72
(k 8 15 0x7f03996cc1b60203292f85d68678519d1e117f04873986ec25a70e662709786511ec12ae17e8f6ee5511c965e9dca3a642a9cbece43849980f2a8c8663532914aaa7670ca33178d8a24b4895506ea122a994131699e98582f114c8be4e21d574da41b3d8645a550b4553085e981649125def456bb50ea6111995c26249f1e94e161f6086669d33bc66122179c32f66e058274cc2ab8af3da7fc860bbd0f647e70990c660b348b8861385fe0b695525a1)
(br 138
(k 9 21 0xf4922889f6850281f9229ac92c2260895496354a8510294a542935a3fe1a1f1af2928af25069847f6578221a8379495de0b3c8cf7c07e4963d2ac18ea0510a29638c5291ea15c54a1331c6abb0519c1968261a92c2ff55790b11e1122de826bd02a1c64aa258342c219a88ca2751695624942518c2d1189298fec07e4aa4a045a4da6177ab54a338905efe982aacba85fe1fd8b4052900a496d0f118324d02c661fd84c5a1e05e5f597535c387c34bb16816ef0f0fa44466a21815128baf7bd0614a1c5a610b0a217290fbd8f7a78e52a44665e954ae2ded1d4c20d1f00b13195e8b5a70e1991c4848dfa514a4a2d3c9a4132b8942c57451ac17fef87f62d6135670652f859ec429ac8ec513369946528bd8da124a1ddec5a0a0f0fec0b02d577d2c4b8270a4a1fd87705168942d6a18e167b028c816053d8b8f61763510d2702f3d898ee3ff0b6f87f604a227f48a567c66796f8c73d8a82c245a0b44a9b6304b7f4c07f6959f7143b1cbfb2bf45a0742a4a05633c93a582d0b34cee7b25144f677491240a9144c2ff25270d2243ff4d8545529854f2634b04552050d351b)
(br 152
(k 5 10 0x1f01138fe7118c0ca40e0bf2d983330b0d8947187)
(br 96
(k 8 16 0xc2022a10ac3dec1388025f5e8440e15439c46a53430b0195921a897c964da1c0fa48ffefc51155d452d9954c22a0dc3426c130a1c12506bfbc5750aac8a543ac952057105774e42c512a8ef0a90efc3c595fc38435a8583c4a15f52cc8e2402c7fe1a01308614912a18d806b095403098d42ae2654327e4149cac827c9cca809b04c272b20fcc388738c1964661512badd8481fdac90c1521df80d5912807b6130e8096ccac1275ef21c38585527fd2cc3708081671431b27)
(k 9 19 0x2e11cd200ef9952a7263570965202ab8525f4f9f9ec0501271987207fbd4195e97b2a552495c7c1c9f92c8c571ac349632b7c0ca412c06521f368587f25f3dc3849ce996381caa03f3c25532ac83fb5985caa629543fbaf7f1c46d59d6a180fcd690caa04d6524d6954e2bf4b250fee6c851f9c423afcd207c896470290db4bf38844c1369c79c6a5f9250fed942f0287e1f8457e5fd06808855fab85fa1105a587f69211caaab25afd0a1548e851b1fbf8585feb334b0898130bc3494660337c91890c71a8c8e494c2df1b01a35133fa51be07078fccc0d0d8040eef25528887e1b2498451249852c131f85f2a52cebc942c376f82c0f6f82c4a1b170022e0943496ea320bf2651300f0a680a0142c3f94bd289554246b0951409051ec16a51f84c239dc941782ea1a77ca513022a59f5faa4949a611b08c0a2a924470283cc211136f858190a052880c5fd954061106d440a97250d0a41241a8f2391fa1d136f8f5ea00c292bd8a5249ec1a24c292859be1fd88e11250384bc21450a261611955c2d22a9a49abd11814046d2c9c7b05e3d428597fa17f87a432f9aacc4ca501c0a4a4ff87f62b4fe9b25199a42b82a8955eca53044cc2162a8489219a944c4f90ef447eb0f5e4664a09154bf9b611b016715))))))

private theorem closed2_12 : ClosedState 0 238 (0x200000000000000000011000000408004001000000000000000000000001, 0x110000100011d5049140000010000000000000000000) :=
(br 142
(k 8 15 0x3d28838411bf456ce3dab542496da882f4923828e9cc223da5c1ed522552a11d8666e2386c8c1fda84760bd51d056554dbe81409490ac27a20b2f5303a0e0e81f74174d30514aa04d039ff7ccaa5e160384923ecf65f360f5318552661106f92f07aea191223158d90f944125709f6eb0495c361f056707f4bc23c23187c462703f423187c14a1272f9d05e51110e86a0885e11df6fdb54775203e5e892382844661fd39)
(br 162
(k 8 14 0x15f6a1d761525859c28590e3304a58424b058f868016ae17d919f6c28960b0ec387d0d1fef0040ab2cc8cc0ab28750e337b1945e0e994e49a37092e90e631a866631d3283a7d1f0ba90bc7d1ca88dfa358242b01412721c1e2733e4566b1b8260095d242b248589c537b6507f67b1da272b5eb284e3a72078dc3e122b804170094e1c15824f61a150fec9c1d630f978290a1f259740f90a1cbbde4c824f634492424b509f4f6cb52199ec3e0a06824f65d27df)
(br 92
(k 8 16 0xac3d0fabed52871da84f359a44aa8731828126a1443e02bd319542e255095e1412b84b2870fab87a1f011442e12ca688f52e870358f1544899f4b317a4994132b084124b318f4b349328ec941c13ec0e1a59329f44a10c771e010ba44e10d4110d425932b7f4a91d9447d05f5415f32297966ca328ec946c972a85d4203ab94e1c075089443b64e1ca3fca8a7c17089aa141f0501a054884a14bc54ca0b9943e9f571582a572710e4302849eccce4128eecc0f9d81c0fb50a096668929f61c92004662515aa4a6a16713c280ab09fc7f37e8da84852493836d91cb1882764289e1c1453054244267351d)
(k 9 19 0x27c86e519a08564e2bec1b7b19a88ae51088257b754f812d66a0f41e337d991048c231ec7c1a3d8ae12821593ef8141f35b640e5e802070faf59df40450ee2c729a66842e0885dca1dc3ab85163077b070beb38155c26ab8b8ce2233b944217bd0a20dd112838d84507be8942a20b7c4af62385d223ed9934ea364e488ce17008ed041908d447b25079655cc71ed0dc2758861c10857bd64446b1ed047b470da684b28288d8143e2a01dc4a6c6032367d515d07cfa011c4ae4129aa5ec4287cf6c2a9288f657011b028fb420aaeb380f8aa3d7a1a410f62a413e955445733a7cd41b05090122515a082a0d048f6493e8ad0544708efb7b15850a71e5505509397982d15989476df549947157014cc1b31ded2e289985c114885c7a654d2a84802335e8243a934cc1fd0c824aa38ab995ef9409639b2ae4e7212da2412ea2436260289c5e531fd9361b26f141b171d43d9f33c480e6e1fd88713a12505f61b628dc3fbb3d5144124b128077d33a081442be92c1a051b1de511bb7df49f92141fd8291d32e519d423b3728495bef63db944a420cc8fb7b12c48577fcacca20aa2f9f56f89566f616366497ab38f5673d93e47ba2214a2ce5e208bc962172a68d8471b1c81f625904461fd8ec4aa27794c149dbf660833c11fdb7d6625d51d))))

private theorem closed2_13 : ClosedState 0 238 (0x200000000000000000010000000408004001000000000000000000000001, 0x110010100011d5049140000010000000000000000000) :=
(br 162
(k 9 18 0x4491c52048b88cae02852a95134d8cf6008dc96a64f0dcb2090f934a62327d8dbf63a549041e237781e41f31555aef51a0cad41079781e292bec54ad4c62142869222bdf716503c5e0489f2d604f680c48978e5c463332141e2b004125e7119f982a48051a80b4d4210404960d3e95425b88058ec5831540ab2522cb18f62288b67060962e0211699c4ac33f58bdeb30e21d8aa3012c99c7c00f992cc65705602632bd18b5a315f6db04c18a2016d958026381806376293e4ef8759293148e15fac0ab23eca0f994aa9121c4387c5fe0089828535213452022b9a8e6c70301febf1fef00ccd640b806143e279799453b6144141a7d112a23748c18ca17198dd22b2127202a85764b2e496208dca20d852915c7cc62a009caa9e100aa9854f8558c0be168c7c4b1c253ef19b59a73e5d99f6bd19954e61c742c2083fac7518f617f8297b0c2f0192cbae22e40ff870e8024979d683914c3874e20283fb5a56150b27)
(br 92
(br 139
(k 7 11 0xaedfb6a8aec60cbbd7a9769b561ca614915ca9f04a5d0f060397a9103848849e024ce5e4f488a7bc138684e964fe1150043e63569ec0a8c94d7b3e288049c191bf45e0f89fbc6603f4aea21ebbcd427050959)
(br 153
(k 8 16 0x2a14805ed3e7085cca0325c19179941532a8a18cab23e0d4320154a1a54b27a3cca2653ea18d98e5f7985e1c247f0366e4776abc553eacc4a5e869e6cb1d46768f44a5e3bd307c2e09138f4bd27f857e04a885cbc2b3b50e271a8b84fc215b1c2715afd3e2142b281847108087f2c70189d5d67bc8907c7a6313f980c139fe406698449a270d4bc245286e2449d4513086dde350b8691e1b411ed3ea327b4e1401eca7c0342ac914560a6327c014f9ed6456d38733)
(k 9 18 0x2e18c5e556284c94ba525480488ae494352e5d07144363d18e871a84b4c7c51899f50a698150a244aa12d3012143e3d35252f0752948b047a1b090f42e29e56518492b312a7dd8025a6523d010bdd8024f251624a6380406bbd113e596b48306c12a9190b8a47163034367527064a70a3ad121359a3d4427851aaa852094b89c145485c52a24b2fa144e05024d5044b9a697b331ce209bb83568e2c725e8cfb82ef10c963563acc942928d66bb699e9a75212a5d06e70ecb422b0ed8a3189c6333a7cf6bc5d1ec3e51493084b4bec3f347a259a0c8200974ce4951147844cc710a5c1205fe8913629741f5986c4a7603f23fea88168c289744c272ed1e8b8ea86fd0bae2bb0b98c1bec340d41dd8c83fc98e3fa19e1510f309dcf08c727b653e3e5984c6eecaf2f85d7a2913b882877c7f443c2bf3892d046159afda27350a8c0ff02ebd5d25b8aecc70a5e2a07683de03424022b0aa8802c75faee140924812bd1585434bd428a44e020a0fa155204476ae530bf79a8122b42884c610a3c7c30b85d4a4518848a07fc3b1c9d95641b31801318f4266dddc18943d534333)))
(br 174
(k 8 14 0x14dd62719484ba0820d078ed8a4e4210812275a898ec1790e2d89288621484bd32084531d093301a0328c075a4ba228ae8fe40100466455d9e8d51d0d4bc7c05fbb77823368c381be52a5e4a991987415198e4f45de08ce1c242f0ba543a1e974a213028d4cc568f92f289b0fec961349608012894cc705c0494bd875a4ef6289ec412986b1c5626c3fb09bdad45621042494ff9ec109ed94a25f5a4a00c84f6665dbf)
(br 196
(k 8 16 0x4a8a544e68518c32dd67c89e27a8c5402ce3d8fb1e68d191f7eca0793edfb00a547431e5474ca9901e27c2994bc3abf1557284290a805ec4204a842a0d1b0024b7b032e2294bb1c0286a12f1bf641108ea690a049799532a609f27b04d427df301a294f0f2f4d87f6aa2787fe01b0a9e0a0fe5a2a204efcceca5614af4290b84884563d4368915509788ed144a64743d6fc925e09c885c563d89e852c5f9790c3a020d8ea9644804012f43d3043dea10281857a10aa5457026a1550555c5692952f4f2509a014333)
(k 9 19 0x2b5c8a289144aef6965d134228520c1b28dc8489cd13da14847b42a58a27b68ae9785ff9fd2ee526bdb281265030c63d31c9135029442442639383f321a0aae90a5101fa355dcd86c934a6125a938a434065df31fca185d3655263268ab2c8565e88fe423814a2f60365a102486155ec121a350241e9340641108ac34558e3565bf15460f9a1c2b36d51245f14b8849af1550e290a652491ecc0bf51d46f544bac92851338412271255e328994536e20459685769607dc5dea10ca2aa1e5134aaef508480e04b89df424fb0ef070e8aaed2cd4024e52e07e105fa450fef1c0479bf8cb21a33290ecba120d42853284511108ae2415471d9424e01d42652645f8a2a3b4b01c3621329da6323fcca9601c221710f9994ce866a21842ca06e2046276599c85422a284ca4b05496ef429ac791def074437f45fd364db443c65158989ff03166ca4ca242ebd138689ff037102e5494bd9724d194a2a9d109138ca063543bf052aaf30b8bc2f1136c1d424d84cb90981fe7f1d978746597d081fbd3c55178aa9fccdacc03c4834065488404534610a24ec090ffa63478f41c3e01fe3d071497b88ebbd0c98c1b638d49eef2fa1d3251ec093d81fd3fcdf89f3d1c4574930bd838743d3180263b90049e8a1c884029a13e123d4fe8ff22fc9edd5db09c47f94d22814df3d93c022f8023efa0fe686a133)))))

private theorem closed2_14 : ClosedState 0 238 (0x200000000000000000050000000408004000000000000000000000000001, 0x110000000011d5049141000010000000000000000000) :=
(br 148
(k 8 14 0x5fe4935734d60e4a2ae5f8b8b97105c5fe6b4f1e49e6b0b215851147d5fe6a6688a4753d589c874f9ac5c5ea08de3d2c4b239ac0c4c22b39ac570087cc627792a522010f4382ab228454dffc7c92459a17faac02c764801144d6528289150545d0a93ebd7ec70f06aa88a3328ac417354cde4295982e02147340c0fe4bfe033ccc78e7157acec4568c173392c174183c5fe2b49362052acd9626ba104635172382d526708e05211f82c0401018cc148a8b868066d5e88c726e2247e5d2ffc1d186ce392cce2a6bc9df)
(br 88
(k 8 16 0x3452c5fbf121ac4588cfd78e283c5fee1258595617d83cda03ec49666d19b00c0247d87eee14d4814d1668fd37625fc8662b2ac0a0f7ccc61bb3576c431d397784542e8c4880d1e1f0bed32632b8ee05fe068f2b97ef84cdf41c45fe4b154da8d54232a8cc8e119541f36048ac16330916d62b887f60b175983c088cd8e596d1b84f94f159ee6d2cd621d5a8f333d96ae1066565d1a81994aa1d3db5bee48778a858cc4b3eb746792568fa7bc9c7a10465dcd3ea84e11528f7dbb3883cd883f206052b0bd3)
(br 92
(br 152
(k 6 13 0x5d872832b268d60d011b2ca1337174d4a20acf50e631487d8315a5d59dc0c1c44cfb76aa159762b0bdbb2915a1c0437031350801451f05)
(k 9 20 0x22d59b41f90e46a07b6bc87e41cd0cc17fa788e415d1517401ab7b21d56851ba872457d9ec3e412385f263210bc011581fd15e48469c1a93da20f93da0db28e144f46e85294b3249c228dd0a8305fedf9135199a3dd18850a291b90544c93921485335997d2e3cee09a8513489dd051220891ab368daa1414487b41a08ae1c4dac0babb7b48b89df34ca04d1e5fd5089f7128a2444ea724552271fc28c68713cf8022941b5898831e96364a44e5091e2a1e2ff067624b29b24342f9454e2a0913866533289f6963192d4e51088e4d415568090a2723d62521a5898f068c5c5d649ec4e0f228894b30c4ec907d8226714a18e63c910a41e2f32f7801c9270a4e45c2f1492ddef4836683d463f81f12a7608a82089a8eec66c729bd8cff2082c8054c2fd1fa28e46e0b8046e3f24b589e4872bd21dde330116a2b4893ec2b9264b186663648f9aa840a944f7460f648682a6b03b76f6c95592436e24727750a2aaf353c14a3286c405519dc6602a8e845d3583ec4544b1b837241583014a2a120ca2273b826a70515107241f9a11e82a71b8980d029989e8c539ac55936a1745442c9631ac4153a3c1aa2350a592331bc28223fd3360d2eac3d0168c1ec939328180350bbe0c3fc1a8c1f56048e456ab51d4806ee01916c409878661a3716656962143c00c38ac92134780d046ed792fa002ad2eac899244880d04832844c571e97406e22ff358a88513055af24850ffc15147249282834b055921a7d55))
(k 7 16 0x8e0513fc4c9607e51e172e84cfb460042268ebd02e0a643fb4525b89f4ff243504402a299007ec553252a70087544fcab470bc2fd1c9acc62668c131fd854a50a0a9204c4129b846692ae17d1))))

private theorem closed2_15 : ClosedState 0 238 (0x200000000000000000011010000408004000000000000000000000000001, 0x110400000011d5049141000010000000000000000000) :=
(br 88
(k 8 14 0x122361391e36cff094ae751746c0900495424e07410026d2c92a848c73129569168a6c75258bf2494dd0894cb54a7b3fc1742e2aa127c88b112e6b5a0c290fd344db36025666d4da792817318542788c7e645b2077965964d44f5a9b43e0042a4a91068d8369b05d589e960e2ce074f0c39a16591584b36cff2ff4973f964cba1084324a093505092af1e49a2b2ceadfc6cd6b2c234959253f)
(k 9 17 0x3ed10781f4283ebd65b403c546c138543c8a650558e0aea03c5c5713c282a1ac71ff8c70f49a11dedd2b0c6820e208d4d5152ab8854b5814ac910284d54d887855e6bc47d90a050a83c8e3637c724422c73f8040ea60095279cd870271708886bc04c4e38178145c254d644c07c9b410a08d4db4383e42a3c8ac1e362665b31bfe971393cb222905826d1149c2a6102a594503cb22775b511442c61794e45cd23a5899f87fa36c4d8a2293ec0602f2e7fb10a80215c70f0458cd90c822012b1f21c6a230146a160d656114d0458d0ed9792f422158640c023f9b4f3b2ce00b973fd6b381e4d11412130cca11cbfb61bfa5d0ed97901437f9951c154b0540e549cc2b4215ac91e3e6d67f815bfb39ad22146445415751ace5042c9c570088e5507a1c8216136450ed9790569748bcb1c5106f979058081b382e911342a063ca1c0417288bc349c6c470789c0c879c4c547212bc26ea25d8e0f51028d42d0e124fb6ce6572bd220b8ff29a2b0bc2e232393b2c0ece33934c3d930c24443938854f2024223571658e6bea53c1304d9a1e6308c6ccb0ac0ec70440ec60fc117bca1a3cb652c8435b881e924736ac42f2b8542b03805fd9fe3faa5ba973582a0ae6b8a0939e21183c114d195471c24114b801c46fe3fdab36b35c411398e72d3c1dcac5e0a805049c12112ecdff9f593f25))

private theorem closed2_16 : ClosedState 0 238 (0x200000000000000000011000000408004000000000000000000000000001, 0x110400100011d5049541010010000000000000000000) :=
(br 92
(br 72
(k 8 20 0x4292942da1ff8890b9d51eab51025bd57cbc50f90cd5fa9f278ae911993dd61403a2a9d9a0ba3c6c177aaf5228f75b50ffa85508ecdc4f508043a1a1e2243c2527d86c559b41a370f03ed43ff8f0940f1e8d92d6a060046e1edaa443dd5942a50c6647b58256a3baf4eb2200824429135ae8dc3d04250648a110745fd03ec760e03874664f771432207a90f0120743064123387651ccae092784cfebd086854cd4131b83406b11d8124f038124f038184c3cf32505c07420940d42b165b30ca0ee5dc23ff5984c5589cab2bf562276548874761efef20343c0a2326b488ffc0e1eea12614a226b3c72b0cb0a215e4ca823561)
(br 138
(k 8 18 0x58501e6185328d835a080c0ac209fef603c109c9a150f30d3dd4850070a65028d80d01c781407835aac73d8a81e77139ecf615d4963ff06af60333505a207c8dc0a24b7b1780cc2ea89b51d5120a21c285d7b11cc2ea199ed2d0454428142f62138458e9102e6874661e26054bcf61742607c80c0a364b1ffd983613105120dd159889cd1e226360d0f491fc51570f4fe65115e8033a86c42da1b74436266284d2f660559c3c088b95c7a9e86214ca2f0449f60367728a2778e134e62e2f270457a338725)
(br 118
(k 8 18 0xc1689e2ab31c86338515f36a01e88780fba80d0c1ada31bc4049ed0db5aa4b3c5b24485d9c12270071e79d5ad744da1e471626d2110cfe33018059c4e239223f3693ec0f032584b3fc0bf4f6868fb6ff83e7f038123303b681e41d0d0f626d0f350bfb1ca180841c229100a19fc56330f07e868f627b4100f6213ec06750071748a3c3c3f6207ca19d813ab8cc3c078fd5c56472d4c6851703c0f45642393ec1a0f4c6391087f89c24fcb6a480bc7ab81c47138561767f8d47fa23b6c1f20501cae7b1bb3)
(br 142
(k 7 15 0x7828440604436da0f24baa18aebb29c1fd5dbf8396b53acc36598fc4ff3d89609af155d8857b15aec1fb44af8735c408822364887e22ea2a8603e496611050a91029d4714b15492bc927f0f1300635d7a44af07d83d0c1311d8d6a4b5987fa08aa43d24631c854ea0f3b251239a7f53)
(br 98
(k 7 13 0xea8658a3d647aa088f271a815d4050f8db69245d0f007d81cfe15672d4243c45358748f411d52c9c3e55ad4751151e1d03d88543c3ea22892c2a48a3c2a5afaba94e5103c31242f0900e1543673525)
(br 178
(k 7 15 0xb8047b4b5580217750510ceaab874114439a479d5eeeccd58a3fccd6408e733a8385ebd0a229d54c02bae3977343c5d138240617f485c5b10e8d8ab428a2962b8089814ea01c662271210bc1338a8814241e0e33e7ff9a815b4c51cd8877071783a024e082333502b6b542c90c0409110fcd25)
(br 84
(k 7 14 0x57c904a735b6daa196a6315ac92c594884e3d4b8255e0ab7442b232029ea6b4891db71c561e03aa70f59d50ff422aad4edac53d436da9fb140704aa5224fb01a1b887f0f0d81482bd0f87e751fc17633a93ec318781b38bfb1c9d42f2094434060ff52c240495c6697018c9fc0d58a392c278a11f6320feb1c029715863ab7f01e06916b259561303db51c9c4f8ff40f9b349)
(k 9 19 0x8601c361943350258e10d8e4ffbab45edc4851e4126b4107d801ba9050c3c2fe90a1f0d86b432fcb09c4144301406af638792cea1ffa4817ead4c6ab8f108f24f8f6891994432093d1ac324e1f4307aba5118eba3ff70b183dd41f078292cfc0484584030f59054f56b5394e319f86313a443682a702ea93e403fa823f15710ac0486405751515b888e6b01f2151abfb08394c07429e4ab448dd0a07a6a05612e90a27fb88a2209440f9f35a818d8840fd76d48ef37523c0a410f4d4617591154319c214883ed9a66ae9441ff4ba031560a399a3f2eb04a28fb00e3347c54561d3f28fa94f1c3da297419abe52c66a29745d07ca3ec6c9facce230acc1d30bf8425f91512c8a61c13341f3f30bafa8b907f5863f15158a70aa5e698413b0c1f6716b41e11563ff3d43201298e9d409bb0821f271a8242293824146b02a966b2294c9c0a93ae8754721319f817448250411f51ab1c6ffabd8e0a22a44411d53d5cd05e8523ba83a6e8cf642e96138f5ac0749c7ad6a7054ea897b617f592450a27d80ca63a8fcd6025d442b207190b53fd9f86d0aba2b05712470740275537ae38788e0f0560fd13082759708f45d0f411fb5802617504115ab4894ec20512286c700342f8b14bb62fe1e36308fc1a8fc550b561fb354fea24454ea2b514b4913))))))))
(br 84
(br 154
(k 6 16 0x4d159c42a54b0db24d07f4322f4288cce1f014471fa849f91b318924611baa6ccc84394658e675ea840e17717b2c80e232c8bcae0109)
(br 142
(k 7 16 0x4312dea5e10d2eda59a5cda564ff00b520711f149ff7b01117d7a1a6c91198f615489aebda23a8da3f0d919ad4e36bd8d62333244150d36e39a04c6c2f6c9b222460112f6289b89b5529b4b15856ab0ea38fe1e23a9c36a3a9c567e018f457ce230799a495e7108891717ba10acfa1ac4756272c5d45471a13b)
(k 9 18 0x860715ab94421a698c0c3e9b5248a3b010267ed1152a41fd038ec4603a5f341187cf2618442b1fd907c652382ce00f280e3b48b344b0080c0347e5338d807f6b5b2cd1dd88b22cd8b74008ed0de415a49f912a1d1e533878866b259fc561043edb11a1944eca90e9c61c22c3e683f019046cea511343e3b0543f771b9346d14013b82e8aa147358013f23e50ec0651029159a019440a363fb858c0ef04fc8c2302c2b399908fe5903b1c0723ecca01f21b071446f903876be7e1c87a11363e130b8f437cb644fb0b93427dd38229626a3815434397ab83fc8885c15a735de817c8ab857ae5439c8364a33ea763112b86c1dc5ec030b8bc7e0d87c1e8203db54e12c34825929e5cfc6cb8b28da0605c467ea2225383c10ae4af1eca3b25c3573ac4cb0e07c845ff088553f2da4b86a5132aa41d08945df70e437d1451223358843d078d6836a0a964427d4b14e7a6b10c79f9984735a9d522f23c8e1f0587034471f438f4aee2f60891c153d86eea4b1f11e06571b3543d34244d0591c54265ef6d3c8f27602a3e089a77158640e96369e434238095c0e06423d071cd32a3c628af37d5ce2cb9d6a0a334935a0900a08028f820f00432d928a585711bc83d1e76238bc76010d3f0fe0e9701b84ce0193476021d868d8fec7039e42f70c3a8403994070b814caa16d450fec0c8aa39e64b6b717b27)))
(k 7 14 0x7d755985cd111fd1fecf5b506ba8cb1efa66d98d841972c8541a052703f6991f10c470cc2e4763b881ccb76590ec8e4b029142192c761ffe0bc89f2590cc115040b820be71dc44c470fc8e11b3196594540733f45dbfe085319b047fef13a8fec3b997d3f)))

private theorem closed2_17 : ClosedState 0 238 (0x200000000000000000010000000408004000010000000000000000000001, 0x110411000011d5049141000011000000000000000000) :=
(br 148
(k 8 18 0x166d07e4d24f68d5b144f2e879afb50f1f85d2798442c4c3f6c455b083de24bc3f4aa16d11ffa0c2ff97e35418143f26d68cd936690230f4f36b644f7889f562f1f80dfd3762227c536aa4a2acba2fb107f2c7688ffc3441271c72ad89a5b466d89f8c71fc9745d17fb341baf0ba308c3e0f04a0317fdb2461287d882bbf0a9b54615a482d54851aa0cd22c764d255a35d12c915185974ab0683d3611928022f4882cbaab0a1195cfc9b2bc18022f3c4fc472a85829381e552bab5220188cae5233095905db10f4d8941719a44aa4b6d091cdc31e4170c8cc5e5ff57c7ec92368344a0697a455614673c93cae548342f9112aa9a8171506e44660a066bc790ffd5edb074207)
(br 138
(k 7 13 0x5fbc36c4437b042896287f6018ffc3f26d27b48f13d83536da611290e431b5de575d1b46c676888c86c4cc4f589b4669205c2f691505fb34a19991e21b696285f5078c23383cd0bc3a650061710ccc56c68c2c1486b0e85ff060fcb485ac55a251242123fdaa1602ca4335af62f55)
(br 174
(k 8 16 0x3df62237892c940e6bc0f6d5f8fc031e43e024bad25065ad2587e5a4b10c807ebc805a784aa4200d7a36b452ea3ad7092954240895c06355f87fe1f917ecaa495d0ba6b2fd8428503f347c20e85e01f32b80bc209ef2a8584611f0ac415a3c8c3f7e4b10a9941a44d6864b2a46d66886c68d740593e5a29b1ac46ef2e9fd5234417e69bb1a3014d123148fc1e4a12660585fe9b1a49407ecc34e47054ae0a9f996b43f2146c22542b492416aa2b91e7e012f5ac764787f63287e5742524aaf0892330941633518f95a5727057b)
(br 92
(k 8 15 0x478250fc58e062a9a51e7535ae80f4370a792c030ea86ba4b0272bedd57457d9ac0c97e220922ea1b4f6d0aa7aa0dd4838f4307a01d5a0c17f47a8375019aa185fd418ffda5842ec3f20743709f98e55abc9f94fb1384830ec120205025c2ab030f40a3f4183a18877e660240cea01d631e750ba01672c49cac3bea048424b03c781f91a825d447030d3141f905184350285c028e1ed392ca703ab29c1a4b3a80cba8537a3)
(k 9 18 0x1d0c3ff30808dabf108192c27e46143118387a2bb15d02442433d88617d8be4033688f466c27c9ed62bf07b449e29c9f24285f77e7b6893eacc76d490849b688d8fc433f9ec29538ce6dd411ab8474e0a551a22157acdc4f211fa23fc523ec66494d8380933e12aa586511e1f2bd429fe55615f5414f15f93e9a0bfb8665112a84842ef3f93818dad14d954750f8150abd056ca85028180636e12a90814b7e41f1e0b80d3475018895424479fa145505270d0fc0a232b80657af13784033698cae0148e0dc5368052f018358e1f959a19123b0fed54969b714f2501c023588c84d1368da36b3fa82ea70d04607d9375d172fe57f97fe6d4b89a07089c5627e4fc8482e1b7b08fb05c823309073d813c25510c0e03e287f655995e36238884cc210d9ac8e23ed62f1276d031e2da13fe6d4d97f6c470f78fcccaa0203e8e421b3da9c07ecd603d1092a8692d194e44a15741aa31293c10d1a6c9e9614ec23b25bd8bece210f45e212587a85a35d8f042765fd384a670f258964e2187fea324ae93dd43cb1cd506a73840e963b876374188584960227279465190cd5755cb30ffcc232a5c0f388bf66b1e71d0c96e1211843fb07ae93c0c0192c3501bc99c853e03fb35bc9b68d742101afcba2ef89393c8c1ff9843fb07fe1fdd189e4a6d5569)))))

private theorem closed2_18 : ClosedState 0 238 (0x200000000000000000010010000408004000000000000000000000000001, 0x110411000011d5049141010011000000000000000000) :=
(br 84
(br 146
(k 0 0 0x0)
(br 138
(k 7 12 0x3502964ee0c92c077a5708c23078d4ff20645c8e33398280a1b11d4848690b9cc0d9c170222383e4b58309fe3f905b6a581e4709fe3f9058698e5e4e3ab3406aa2b4ab3e570af9230295c5e1183d664fb018460bc1cd08a0780c354e1f902fd1731d485e4e1522e91c7056d4f)
(br 174
(k 8 15 0x355eab8acbd116d40f052a8ae3f820f83ff9244caa633fc846ee0b9e4c6bd2a82a5828b65a44d63078b97c7763afef4346b088dc8e230966b69318dc8e2391c7ec0c099a4aa967905c043a8132a8ade85c058e4b12d8cae1631db6776d5582a1701118c615558ca260b4b18e2e29573f014be34c7ec4735858193875358b97a6ff85c8c2fe8155428ba934aa1f91995c051f87f263de8685e6a1b88c965508cdf2289ac464e050309)
(k 9 18 0x1d64f0fe525a2c119b1237e5241f208d960f31a88d6234fb113d125fa5c8c6b09c120dbf0f0e79f399e6fd2e7e588fd2edb5a1f806f2cb1ce1acb47e82307c93cf2008069a5f99f1ec6bc291593cbf279e59c5f9c4be7c656192c069b5afe0af7e5102807ca58152fce27d880f5897f43f94b815b4cb5b3612c1a03fe5c971fcf3808c977e4f659085eab89e7af0584f07f9e5964d08ccaaf34492e2cb3c865b1249fd6867b16897fdfc5173814cab19b57f842069340608864045715c46bf0fc80d3c03f37e7f4f1ab39fe44f31cf2da0a03efc06ca0297e7f900a9e4b233384805af05c245e1932d481eab3054ea9171b82ea7050151cf117f48c2fe9154e32a9d1c272312453ab97f44312022b93c2f2095c5c4d619d492211380956654789c142947a9c8e4696238158e119fe55606af90122ffb69e6650680d568e1091cca0fc5c8e0f911c7fa92368ae8e3705c5e46ce3695c060d5495f7121fb08cae0b08c04cabd15d86635e8ae02a74491c0fd9181219108ba5802979045c34235387c8e06362606f944d3665c9c638d88403fc87059c04c975f8e1217aac238d95f21f98ec71d2e174627a8cb36281733fdd60f3bd8d5b342c049fe40985a8eae24cd8f55))))
(k 9 17 0x6380cd507ac93cf12c83c2ff24d78ee710fb1c1e03e29af07ba8ea0517f8ad65541a842792cc495e1fc9ba290453abaf42e0b97fc9e2ff3348a09d8e69288bff9a0203c5d861fe58d3dd4f353aac0c85598fc47415e97a57019382ebd0911d4e9114e2e5763e6a7a58c70101857acb1c1f9aea4b12c4791dd4f39b56aa03f34f23faf57e413cb08a289028dc0c12539548209288a26e914b1b1305cf2570aeba112459c513b80c050b9dc065ff156d1141b0f0bfc92d5cd0b2330363a448a6380d841e0b8453ccd3c8f2c70c9a97828a58ab341e31c553db44ca94484f0f17f92c17c89e2c83c4f343fd24ba81e012a20f156d1b1822a2f0d553342ff651444f1aa28132e80ccb0655752448375410bfc3654922173b8dbaf63c3f53c6a1ea7422c85dc7014a35e171507f2ad791942acd0315c06674fa1c6b2394447028693801bcabca22a37e60a427cd5901fcaee39435e2ac6668de545701815093593aa40a2583fca674f83f92745006b225984062a6e4385101908273403159a58e1fabe456ac4ca725c0910815651fea607a3))

private theorem closed2_19 : ClosedState 0 238 (0x200000000000000000010000000408004000100000000000000000000001, 0x110411100011d5049141010011000000000000000000) :=
(br 138
(k 9 24 0x14c7583589463fea0caa0f491ac489ed4506ea1b1ee8c1e2604a521b09348f4199244aa3432c8bad2269544c540c04d457512034295506348821b0983d7435a8c422a094a819fe417a906c1e0a6a05d452e5905cb20617cb203134104e415d7b5889547820d50a057bc710aa73d011c1bb2448a01b48a8ccb554957d44c434b848a089a9c8ad21e8540a8f5040aea6706c2088a20913b8b1c0669022292144e057156b1c4c4af69e07aea212fd91e08f06139ff40a5fb1062248a78a4062e8d53e0fe93eed5562ea00d6a0520aa83f2b117f8a82ff5883247a449e2901b89e4b20fc8115528bdac5d7047b418149e8a10abaaa617a8d83c018360c2e8d6060583153d83c1484407e89c3406069dc062ff3580a360bfc7583691556aa91e610f35a27c955ec0d1fe87115050fc83dcd3da98f2856688251047757585fe0fd0d8680ac20f266c72ff8180d17f9ad5456c47fe06309d2f5af669d514445b5028a87e40302e33788290d86c583463d9a41e5a83d52550555f6a22bee14428a93882550fe4365655d7a557b4b024192fb0c12271503013aa85fe857101b1c553c259adec06a7144aa912280c51229fe5deea17f86c0cdaaafb1585344513fca08ea17f8782e11a9350544fb66954f64f05130062a62bd815660f1a4f6332fd857c91c0a6397ff5433d112c0a125c58e9ef62613c075e0191c2fde049b21710ac90ccec4130b835ea05ad256d15caa1914aeddebd0b37a553498c54740bf7767143298696d25f2920a6612fde6c183cf25e8346a4b25336512e495d0781a292becee8313e14962e0c8a41fd2784d8e63052f)
(br 144
(br 78
(k 9 19 0xbd0b8745e63acc0a01b0abfccc717cf75e2ede85c0f8ac5202af4bde6b20fd0ae053de385c6c4c05cfd0ada53d588501149b40c176380d443a2c4b10bbc9f87fe82a3c9766762e87e0513ab8794b1785ee4289be5ddbfe00aac5e051d82907e86c9fe57c26383fa007fecbcae71d4e9715c560feae4043d5d6738424612e8051af98bca2fe175e4f67c51028fc760f8041ab103e4510300d3e3f0579270fe41c1b23fc2e3b668a20d0041a03258ff28e105068e5148f50cf2c24b3848635b0babd84ff8fd0c5103e41ce5148c93f7ae101ae80fb7986a51437085cf61fc794e5170818039e9f84900b84642ef6ea1d86c520a13760d63c1f1ff43a2eb863c0fe6aadd4fc3f2286d121f06a966b8f2f4be098867a1b7b0fba80ed48f1a868ba35850d47603e4da490d050067a1d368dc6fd86803109ad87ccc633a7ccd3f29cd576c4cc7b3080ebd0d1443e89145ac2f9ed4576d50a12c02ae1715dea3d5d05c855d064be02a2260bf59ac70997431c866abd5d06a51134b08aab35610ba510fc86817c89c2bd8a2850691c7c0eea068d4ce0f41c2fd70aea140092564c2430d59cb942bac0e5f5d13a7690447e0d1c95c0734f28478a5443e0e0384a3d47358180e051f85e03b10d27338d615ebb51074b1d40a02d8868d42458b5544751b92d4ebd0681a759eb19f827f9ac1c0613b50326b1fd8c2ae956050f59a49437b71)
(br 188
(k 9 18 0x1acc6910bfdd7627e7b1eda29e0311c2ff4493c7f067a9d84704b4734924f1f834764a86224ce85570445cab4287f92fee68220d98c5c0a0f98c7a0bc2a1d38da3a93e51c2f9b5d5662508706355993fc430487f34e0615d1c5127f80c47c7278bc3d83fb7e636380eac07f53e79bf418b8a2105450a175ecf9e566488f6c607fa7d7a5852354f83fa5f17882271f8f4673483fa219a87eafb13bdab82e62a4492139ecff6ea210dafc64418ffe49752fb44362baa53d8c1057c0b9f8d5b45e877a1b864120614464f6bd018472b8caf406878eba262bda23b4301b018142f4e9e3da0c4f2f4b06c2e3f3d87e923385c510bd790cbd744dfcb3369da5aacc7f3e2884884f22291d064e2618e41cd248a24766925ec4c4fcf88edd4e514f3eb9028d58e6b0907c119f07f49c0c17f9d47e3de387a6b238658a1f93ea2476380dd4364184c06474fa0e6ae9e23b0d0704e7a210192c9e638d9227b0192c110ba7a098e17f8ae48a78a4060bfcd682861bb5028eb4880d8e4b27ba8ee0c1b13c060c81c860312ca41b078a4a55885ab144328319d3e854189f073425034325962853d84b5d608af34cd3904ff42e685f22b82b6a79061a88fd6ac2a0f340fc8be40b8e26558940e6db355)
(br 218
(k 8 15 0x3de393d2e5795fe2687e2fd8768355dd4bb840f1f907679c74b83ed0c0f8a40406218fe3e0f3f429e46393f41f63081f7062607520ab8520526809f80302808ba8306029da188633b141e921f9d929ea610e8be1dab42807e8e1f756122a187f3067f00c1ee10513330f2e1688bfe0f7f07e01f63fbf3fa0b087f2559b4fec71d4ae1731c1cfc0a9227de0750188552c226ef128ec1ca7d9e4764f04c7657faa7bf1c038483f22e85dec9e9100506aa01c0279c70c7617baf134335)
(k 9 20 0x5f9e44203fc2ec72f05c06428d58e051bab02e03ab01fe5eb25783807fc2b1c22875658f0627f8b2c735107561d4f99c9eaad231803ab0edfb84cc897085f14a45d68983512d5c23e09d391e708045c1b89039069770af8612b03b5a082eda98c9e071740f8e261e36928c61fc81e9f80c8505c068ec226f1bf4b99957343f078b2e1349280f958956c20f03c56028de381eb213fc019fe4b22ff81c3da40f01984cc4d2400cbef2af0f406c65e97c3d2fb38826763135d0698637c8441bb9010244513e107a17f86c82ba07e835dcd09b68e67d0c07e4aa4f3c83c0f074300f090be43f910e39e456331742384af4ba21c70386619aebcb080485f38e074334a489dd8570780c571bab174a25e1ab1cf611c6c43562f248397ec71c956060d924a20e0d8a41e2e5ff11fdab178ba422e97d230bc20329ad9093d8529f5d279ca17cfd78360e1a8140fb1097a2127c80a0f490e43a2f07f67f1c2ae38075d2a9487f86ec491b2bf2496475b548ae97ee12ca5d58e43a0f3303c9600c4c8359d79660e29c4d06b362f0f792bf87b07b69062fdb84971e02a0c0da1a0d746a27cd29727fa599802039247eea17ec7ee18fbb0ba361f07a0d556201eda497501c9f6255253b))))
(k 8 14 0x47cd20280c024b4a845e40067e1405de6c4354eba0fc3e1f93280b9a1c99453d5bd73754243a87cca8f1f8147a1f908496ab1e89845cd27c4477272f5d60210de4d4eb13af5755c010f8dc4e3d2b848178994d5cbb42828ebd97a7348802bd0d28d9a651d8192dc20295c0fa888434a71d83c0c13351d42e9612709dc5e952a86e450108a222f25a5402550c9a8551347af4ad42828e8ae17097b25)))

private theorem closed2_20 : ClosedState 0 238 (0x200000000000000000010000000408004000000000000000000000000001, 0x110411100011d5049141110011000000000000000000) :=
(br 112
(br 174
(k 8 17 0x13e4ca130fc8090bc5542ea26ca72a2f00ab83e0b460df905a35507a0de3c1a41136979a2ea485c0b461f917ec3fb0650fca488a610687fa4925d1898963722b94764785c4b49067347601a3e133154036e4222a330d4be33bd0e95aaf708222f2b5c31f3e271446a331747fd42e8a286ac6ae1a83b17d389d7aae8228804babd371741a2e0eaad1b48654ab492a0d178047dea0bf61d693d43e0517ec350c44d18bd0163866ec2e21d4217af07e4138b92ca317ab83e7bcbb17aea96a32b53ff0f8295ebb568bd5d248f32aa58e1d0caa3150e94e05e7f99f13d1a1d5d2c0d32a3b48980a07ca25ea850021d4bb1c7d241fdb052a008c3092b93a9cc6935a0bc3a96d2aa15cca0f8280857010ee2a32114b1b82e009243e963709e125)
(k 9 20 0x470b97e44efc3ff4ba641fff08ec0da28ca8e3b433f003c204d150c7699a30c25eb1c53f0af58eea9641004ca4363ae9c2432084ccc774647690477513e61fa06836412ba389a05fb4e5d23ab9045f81d5c6d2c4c07198363f430860f36e13b1441a1a828d68cf8532ae0454ea2bd068bdd52c2e6b0658e433ba301ff41c664757131da6c14784e2331ff52d365784c368c152434a14caae99028ae87ed1eae171740d33451b0668a36ab83f68212d326147ab9be8852771360e224726caebd8f3b4570469c5e9228af5b4ca24a16243483b1d1c4c28bb8eeae09a14369b8f07db41411c2f932899ff644ffa8a6cd2ea11d124911ca24507ec3b1e6b3b8388f0dd18b80ea72bdea1f4735915d40fb690a1f32c78ee8e0a1a01c2e8a0bd24ca45a705cae8e038afc27903eda359b91d4fde0a259158ef529cf4fe1ebd45e4e8575010fe450703245713c9fc45c71301a2603a6cd29609a2ba80749519227704c343ea371050364527fcf2a37165a19a8e2011b8bc1b228b871572282a792825f10ffc0d2ef0a6c4963814789153d464a263fb09e26dc4d21106c788f569c50b47124aaa05ccacd02836052589d186d4b01fda6734675e533b0ed55244903f26b5391d3c32bd05c36470d11fce961b5aa1fdd78230eea2b85c6d4b10cd46d0d050ce8a1b0967a2957096a72388ba86a239ad4eda2e14914ae1725828980e9cce20a92895525a1))
(br 140
(k 8 16 0x287c066d788761b869778a87e542074711832392b82813039157e51694286c47264690ff2bd68c92b22f47f3421a2e41fd055aafcbd7080e143907f5c27e2e5a43e4ff9dc361a2ba44195e8f97a0fe9f9cdc2b20201cb24d2f8740217aca170e89df8a98d4296421a9c29605c46290552e36068201d1946020fc8c6fd07838022ac0c7e0185c35654205d6432ac8fcbfe961ff09b297338388821595705ca10f4374ebf3583c0c0300d6404571678442969a124f)
(br 142
(k 8 16 0x10efd2eaf15e2389bc536da369598a4707e4970603fbf32f1fe95411956bd4ec510b447e08b4436551dfe9119c1436da1180c4555abc4a18ad6d0fee6f35c4cb3f95e2bad0b328889191c56e256cd81711a448e37c8e22b11c2d58740da147eae288147e2b778b9783fbf2188e23c88ac9feda26638af852417d6863808445e47491304dceea09bbc7389d5aa45c9b335c4891398c2292464d80888ead244c0c23e12ab4972348bfbd5231cc307f889182eb9051cd4e4707a683aaa0481d081e230550bd7d58bdc4c32aa445e17a13b)
(br 167
(k 6 12 0x24422b70934ee5708446092a95eb4d28917e92451b882a71f91814aa365e87f63ba448412158a21f2a8152e4265134aa135a69c1)
(k 9 19 0x551777878dca7e9c41fd550a3822bd1c91807d995421e038ac3fc81d051c448788c6c6ed21fefce20ff506e732823077156bc8bf13f754476506579ef07c898920981db40822e926515df9e6b43c2ad199465bf5082f7a86d043e1e44c44472b02236c5208781e1183006221d70a6b6b4835039dc9a11a33280fbd0ef2e880ead0e8657a0eb957abfe13f4b05cee8f2380c725511c2e971446f94cabf02ebd5fda5c472e49abfb4bf2a48cb12225461f7ab68fe0c6d38d0868b2851181fe91047562baf43ecae11d946fc3f92fcb251b85a2fe3cafc461fdad2b5ca1f12546e5c7708aa2fc655ee1654d1b4ec06a8c76f21fd6908c0e07fa457e1fc9ca511587c750ba6d69f80832230380f47112a40ebd0e857c89864aa071108dda47694b17a5fdd6952bf5687f4910cdc87c04359143f61d0295a24814523d476e2220e046f445292316546cd32819ad0e9941f63b474b1c22fe87d5f21fd82f07d8ad724dad013f0fe5faa4ad226c84720b8b85db3e0e4bae44d7f2917a07e1327fcf83b888caa223b81c4655694b1da2918dddea1e552cc1fb2abd48c26b29dc961f4703015c26926c96465501934046c9c1b5a91eea038a51e6e07ed1ee15f8c80f538d8180ead0111e320303c0f83f63dd4346d509940300ca2833289803c35481ff8f5e3fae41c0d238ec4114fb2c731cfd2c2881fa963b53868388e913280ebdc44429289ad4e370095a471f9c436a7170063f293bc2e225680c7e02ea9a5509)))))

private theorem closed2 : ClosedState 0 238 (0x200000000000000000010000000408004000000000000000000000000001, 0x100000000011d5048000000010000000000000000000) :=
(br 108
(br 154
closed2_0
(br 158
(k 9 23 0x28d4039f4fc6b4600802a5db34ae83a0d4cafae103a32712e85c3821d47ca1d08f080d48425d53815b2173642e1fdd180d4c240f809c27a0c86907db048f5767c2bcf8247217ffc257024725702acc7e1fe8724ae20f784d257ad134f0043a33023b2c30e804d905e023617530901fd01d68b40ee13870c038489c7aa6298754bb201f4eba352f19c4e62148bed80e177c2cb011b1c53ccb530bcf83f1a8c8521d0195f6d3e9a0e862254d0743c2ec6fe0cc1718b583a27008789e0153a8c941d008c5ff6c671087c1e3d5709fb60305007f9ac1c524fdb0055cdb6edff08065d008ba674d1393c548844e67178a5c2268f0669e0a2313cd22303aa469275d0147a013281801a3129a45f6eb41348a3d335d0f4ae1c4664a469e350cc0c0f9bf40627939be41d056313c421481faa7bf397907eba5284884ab1885820948cc170783e5740624828122081f2ba03d746266275a14812211b818d4ba5a008e8078b849a54d642b87e35010baa42415a32b51f8480913d68b574a564715da947105f08125702812bb2b8587f35a1347aaea6fe00a0f2be6aac4d3c6518caf5af38e208fc27e807760ff857e3a6da7cc69afe2b9fc37c8fc3a0bff8366a08bff1f5ded98c1de413a0ac83c2080914d200ac86a09138ea982b9466e45e12ed4c04b22c968fe13824046a3a0a765483707ab8a4ee03d5c462d4f6c8e41f4713c4e827a1fac819019b89e328787f63d2e9684f5a314db7)
(br 98
closed2_1
(br 142
closed2_2
(br 102
closed2_3
(br 156
closed2_4
(br 96
(k 9 19 0xa507b286b0bb2da81a32a971c02490921e374ff9081a4e1c466611507f69a61808c406825950a27f5967f01491b024364336c7a178c53ff6ea9350d574290ae0207f95714dfd68cc7afebb2e872e1328497e33884ba660499d96212e8ca2f37570bc62536efa5680531330c4a43328ca602a8ccbc2194f4630e028371c24bb760044227db20d3e1357febbdb17c8ae33f37f18ee1095fa144e5986a85f30be4c433c29781a3501a08a90a1c819044502e2744b842a12620a18b283106a7f45e6d93974a564528a412050ab383429270a4be57652eda8861531c0605272c97442c6160270a0d04802426e1b87d1c15df228b923802170b17c66426e85ca62f94fe8be216365d4856b75ccc7a91c86a9a136e0ba2416372283c170a8a4169219802520d2b91201093103fa715499409c719f652720a14844212180a7d8e4e5d9d0666c85ee67c42cb034fa0fb0c45e19850062e19048a405c4e190b448198828620b884fa6fd0167d2f07de3832c75a82f17210d8a9311783fac70c859a842afdc4929d058a8d54a575d1fc996218096a07c34fa42208583ec00674dc82234785e192085c280208e0263390b5a828a9215a8d93317859a80a2704a7c6a363a012cb06352986b466a8862185fedb53671d49c0ddd8480d18b099524141f63976d401410090d1f20b7c1efa6e8cc3e0b109041e058282f092e9a8fe4832ba9462490f462356199436217db707)
(br 162
closed2_5
(br 157
closed2_6
(br 87
(k 9 20 0x170cd581cab2ac043a0a0a82a37030ec783ac675014ea0b818574369268745742814ea021e308dc3a46208051c5fbb6e4290fc2fd6fa8c3221754785cdf2333022f3120cc2fd011484597d60feac8a0f28dbe2fd2e40f0ab2eaefc7507ec2fd195702301ab548a407e18041f6c57067721fd8a9f46f6e0ae6fb5c8640ff178a94a9a15c2fd799f10b1ae88f0fc3f8e0bd054e021e42ff771082b08e103bc86b72ba029294e2fe88c4a050940114bc9fdf43fc8020a4dc704402336c864a66a03c8e212299a241fd83c6517ed3af5755ccb038a43742aa5740214865561497f4176cbd1da9f571099acd8e05074644ac6365a4021950c03b6630300eadb90ae1154be98dbb38651f87ec4611904d418c488c14c72b9ba315f82c0bc208cfd6605e70dc0c18a9dfc0aa62f931dc20b0232bdd854826a022095c7f9188dd34231882f98a31781c043a0f188a9bf63b840e7081c1605a31567d94e0583d3462230e816d408a948fd15063c2394db709)
(br 147
closed2_7
closed2_8)))))))))))
(br 168
closed2_9
(br 102
(br 154
(k 7 13 0x1e9b9dc3f51993be4938bd8f2620dccc5e3115a0c943d0dae946a10ba17dcea8ccc2485fe1f9310c5a6092cb24948c6f8c4041a6fa5807299c5ec629202fd33dfc915c56c906d06450d25050fa9d5fe964f227c9840ca30c472e21f41c622fb68ab43a5685f63312875a34215c3aa3336394c62b20cfcdaa319d2441a370d9a2b30eb5494d141c92d)
closed2_10)
(br 104
closed2_11
(br 96
(br 148
(k 9 21 0x37d74a204c483e0f024048de489c2ea235c71522903c1a17fa85478e12271b942091b650462715908c9659971c6ce415ac8a2df07857af832f8713e59438489c2700fdba93aea240489c9a2a5d258d8ba0dc4e5d0d5131e146ba25e3f92145493b241a9f1521a12a2b304f0aaa2a5450a2712c42c9874102ac2245848fb008afd0f869ff4c9488ce0950b24aa8fba906c5fe0a35056ce1b2c87c525095edb591871ca64eca00a1ce231c54b28717c511b43979942417d48549ce42c0101a7f904e3b244d29811c90bec9921a0e41e2b8342e538514d4524c9231b3245f288252574028d817a91da390d0d82c2c48a6c90b2f4f025211ce24c25db1288af496899c4a589e20f00a4a7e5943fc9be4911abc1e57929086c0303c1f69b27849c81ffabc2f9b093396a212599c9cbae22a41127339846c67b51a36271479a20101c48ffc144bec53c0d048361ffb2a48987f91384b388dd62f1130ffcc20d09e26a25e16118cc3303f21e7794c92171987cef0fed1385e652494c669ff2113fe128cc7c2954848ca4e1602ca4a6910085ed43ad894c16515d59bf134a641b2e98ae14df9a2250b0d44227144960f5d2f95144aa371a92c092783f22169a089c6b4f8dc214b2143e29f3050358ed3026240938a44536a08566b2bf098d1c77169a597ea35689f216ca649a601198fa1c45233240104b4e1cca23891381b99aa4cbde2703ed8e167206b7c821085e4fa9017af5e9799416248904da9525113ac574661f3a045527307b2f640f3a885ac4a190dcd60f9107)
(br 156
closed2_12
closed2_13))
(br 162
closed2_14
(br 156
(br 148
closed2_15
(br 106
(k 9 23 0x4c7a67dba8ef34133e9fc5f23fb07e4210f41e4701ba87c27fa83c7b41852581e912081e0d159d9e24342c3985f43a92c54ae1d6453c1e5587fd57488ce9e152ac3e14590790c0cb894dd412c02891527f93e544710e9661c4c0c96a4f70b1d450a335570a560f1302b190541f239ada36608d67b3ea1c8707c48560f1b13b317a1991066141551122a797289fc44bd0e94e1e841304456fa044329707a18088a93e5e845607439640f3c81c56fa29844565931a1c288ca84131e791304cee7d0482a0e3eea164440e3cbe8ad2c190a89ea13eba9040ed60541e5391144440e7a81df45603c38d9a8d61383c3eea8f0d82f0bc05d5122b03e4158a83c6c4c9117d082858a127b1c0ed52c8ac754792cc22a0fc8c73c8a8ac0115be81f30a045e41507d09f40e2b351422a0a164b8ac9e07638142f90fec1f94db8ef8df90fa560f1350a488a3881c0fb50f6f209110b1361fdbd90e43a1b842f34338445e077b17c8c50b3b21c3a2fa103fb71df142263b25c9fa0705a7822e10981f2b34925)
(br 88
(k 9 20 0xa0ba68ac3f628ec051db087e857aa45740fef14bf968ac47fe360ffc843599ac86d851f861428dc78353d558186bab050b08cc291358d6231d9b6adea36bd5745a8d40a36f57889e277ab580c3d48ae85ba80fb4b11c0a4b2c9c4d13d8f6d14ca7d2c27cab5a27b5927c138fde2c81fb1c412411591b69ed3f20248d4e07e4149717a4411b682a48560fcd8a7cd80dd3cca850fec87350305d3d0fd85c4fb5701d15a39946d4e0246d2e3ca7489743b2b0ec87326b753305be9b24b1aa64436c8649c196707e228f09023b29e27a3c12193300cfa1500ee2f60f4464b3f244d42415158cc33159fa787b434d8ae669c5ea59ed220d53b58f66b1193c6b0f5ea6bb5259f8460925cc9947590c29b82799919ec7b19ccc1fd95c929ecff0ee2b19919ecd66a0a004773d8fd72270d0d43fb194fc9e7b7f12c1a1fdcd8ab740f906c420db68569e0fedf44d2bb44da773e9f9983e0307cda0d3f9f806ca32a086619488acd444031e93cf66e8e024cf3610824fcc54f00d79434d8a9d81215abc9c3f09ebd24069f803ef1f9d40a2b904224612667b5925156eb5abc4ba3a975b42ccad11a2336d27cd82781fcc22373181a3c3b43fc124f038ad22b5750ea9e5d039950e66fa1658e2b6d0ad3d0a03b2cb2c742995244f43952b2664a2e8ba2a09990f09492779989cf60f65d3d1b8853e66ae63af46648a3deab5cd3e82a0db093eecae160a8fe994baa50e669115c3fa0a97a080b9d8dc5ece13d482e330fe8658e10c886ec71e8644eea9a32af47a0c8cc8c7b57064ae9115c7a5d0cdb4326a2f7511a1)
closed2_16)))
(br 72
(k 7 14 0xa9e72bec47622834aff61c8322a1f3ac426da29945a2b508fb24946b49546557b006086190d88aa84db43ad20ba3b5153875514112c1ac41fc827e97ed0d2e549dc3cb12507f226da66160da246e57daa44d5482506250b3084af6d3651a41aa15a554a65e1a74c572e80c030949ff4705b699810c8a1c3a53874955ba6aaefdf)
(br 152
(k 8 19 0x2141ec2ba97a0328a0e687fa2f403329148f5175184eb139a790297513ec0630a7c9e5101afff3403bb0682ac40141a5376ab061750cca09944136d328185e135d8742189c6a030ebc8ff50eaad216068dc364b07c1911c745e1a4b050cc8c1337a197b4188db4b1cd752e54a234f224f60580a3a1a144ea6b0b52a792d54552788c778918c42360cd4aa23502a650e432f5ddb40c942780c964a69418fec2999976251994c2c0eaab49d87643ba8160587e486064c8ea0343438c86627d864910dd282c140cb48945e9aac46665115291841f898421b083b061f969658691fc95e86ad20c0b464a129e59a0b8755df)
(br 88
closed2_17
(br 148
closed2_18
(br 92
closed2_19
closed2_20))))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, true), (172, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, true), (172, false), (76, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, true), (172, false), (76, false), (160, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1.result
